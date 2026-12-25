/-
veil: W26, the claims a citation sweep found only partly checked (Sections 7, 10, 11, Appendix D and supplement
Section S10). STATEMENTS, 6 December 2026.
Every proof here is `sorry`. The proof file `Veil/Review11.lean` repeats every statement word for word. This file was
made from the proof file by replacing each proof with `sorry`.
Part A: Proposition 10.7(e), `H*` rises with every input. Part B: Proposition 11.5(f) with one stock, for every
recovery rate `r_lo ≥ 0`. Part C: Proposition 10.17(2)'s worked recovery counts by a draw. Part D: Section 7, the
Neyman–Pearson power where the scans start. Part E: supplement Section S10, measurement 6, where the power at `1/50`
dips below `0.8`. Part F: Appendix D's `60` kernel events.
-/
import Veil.Review8
import Veil.Stock3
import Veil.Guarantee3
import Veil.Leftovers
import Veil.BottleneckII

open scoped BigOperators
open Matrix Filter Topology

namespace Veil.Review11

open Veil

noncomputable section

/-! ## A. Proposition 10.7(e): the least hazard rises with every input -/

section LeastHazard

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition 10.7(e), `H*` rises with every input.** With demands `D ≥ 0`, potency `0 ≤ γ ≤ γ'`, escape bound
`0 ≤ ῑ ≤ ῑ'`, chances `0 ≤ λ ≤ λ'` that refused work runs elsewhere, own hazards `u ≤ u'` and hazards elsewhere
`0 ≤ u° ≤ u°'`, the least worst-case total hazard over the plans `0 ≤ e ≤ D` at the first inputs is at most that at
the second: the infimum over a fixed box of functions each of which rises (`Veil.riskHazard_mono`). -/
theorem leastHazard_mono (m : ℕ) (g g' ib ib' : ℝ) (lam lam' u u' uo uo' D : ι → ℝ)
    (hg : 0 ≤ g) (hgg : g ≤ g') (hib : 0 ≤ ib) (hibb : ib ≤ ib')
    (hlam : ∀ p, 0 ≤ lam p) (hlaml : ∀ p, lam p ≤ lam' p) (huu : ∀ p, u p ≤ u' p)
    (huo : ∀ p, 0 ≤ uo p) (huouo : ∀ p, uo p ≤ uo' p) (hD : ∀ p, 0 ≤ D p) :
    Guarantee2.leastHazard m g ib lam u uo D ≤ Guarantee2.leastHazard m g' ib' lam' u' uo' D := by
  sorry

end LeastHazard

/-! ## B. Proposition 11.5(f) with one stock, for every recovery rate `r_lo ≥ 0` -/

section Scalar

open Veil.Stock2 Veil.Stock3

/-- (helper) From empty with one stock at rate `0` and every delay `D`, the gate's bound is the admissions times
`g_hi`. -/
theorem scalar_bound_zero (g_hi : ℝ) (e : ℕ → ℝ) (D u : ℕ) :
    delayBound (Matrix.of fun _ _ : Unit => 1 - 0) (fun _ => g_hi) 0 e (fun _ => D) u ()
      = ∑ s ∈ Finset.range u, e s * g_hi := by
  sorry

/-- (helper) The constant `e` admitted in the steps before `K`, at rate `0`, has bound `K e g_hi` at round `K`. -/
theorem scalar_bound_zero_const (g_hi e : ℝ) (D K : ℕ) (c : ℕ → Prop) [DecidablePred c] (hc : ∀ s < K, c s) :
    delayBound (Matrix.of fun _ _ : Unit => 1 - 0) (fun _ => g_hi) 0 (fun s => if c s then e else 0)
      (fun _ => D) K () = K * e * g_hi := by
  sorry

/-- (helper) With one stock at a rate `r_lo > 0`, `N = 1/r_lo` inverts `1 − Abar`, and its weight is `1/r_lo`. -/
theorem scalar_inverse (r_lo : ℝ) (hr0 : 0 < r_lo) :
    (Matrix.of fun _ _ : Unit => 1 / r_lo) * (1 - Matrix.of fun _ _ : Unit => 1 - r_lo) = 1 ∧
      ∀ j, r_lo * coupledW (Matrix.of fun _ _ : Unit => 1 / r_lo) j ≤ 1 := by
  sorry

/-- **Proposition 11.5(f) with one stock, every rate `r_lo ≥ 0`: admitted forever.** With `0 ≤ r_lo ≤ 1`,
`g_hi > 0`, a threshold `xstar ≥ 0` and every delay `D`, a constant `e ≥ 0` is admitted forever from empty (with the
constant admitted in steps `0 … t` counted, the bound is at most `xstar` in every round, for every `t`) exactly when
`e ≤ r_lo · xstar / (g_hi (1 + r_lo D))`. At `r_lo = 0` the rate is `0`: no positive constant is admitted forever. -/
theorem scalar_admitted_iff (r_lo g_hi xstar e : ℝ) (D : ℕ) (hr0 : 0 ≤ r_lo) (hr1 : r_lo ≤ 1) (hg : 0 < g_hi)
    (hx : 0 ≤ xstar) (he : 0 ≤ e) :
    (∀ t u, delayBound (Matrix.of fun _ _ : Unit => 1 - r_lo) (fun _ => g_hi) 0 (fun s => if s ≤ t then e else 0)
        (fun _ => D) u () ≤ xstar) ↔ e ≤ r_lo * xstar / (g_hi * (1 + r_lo * D)) := by
  sorry

/-- **Proposition 11.5(f) with one stock, every rate `r_lo ≥ 0`: no sound gate sustains more.** With
`0 ≤ r_lo ≤ 1`, `g_hi > 0` and every delay `D`, if a constant `e ≥ 0` exceeds `r_lo · xstar / (g_hi (1 + r_lo D))`,
there are a round `K` and landings within the windows of delay `D` (each of the admissions of `e` in steps
`0 … K − 1` landing `e · g_hi` in all) such that the path from empty with the rate at its bound takes the stock above
`xstar` in round `K`. So any gate sound for every path within the bounds refuses `e` by round `K`; at `r_lo = 0`
this holds for every `e > 0`. -/
theorem scalar_no_sound_gate (r_lo g_hi xstar e : ℝ) (D : ℕ) (hr0 : 0 ≤ r_lo) (hr1 : r_lo ≤ 1) (hg : 0 < g_hi)
    (he : 0 ≤ e) (hover : r_lo * xstar / (g_hi * (1 + r_lo * D)) < e) :
    ∃ (K : ℕ) (L : ℕ → ℕ → Unit → ℝ), (∀ s j m, 0 ≤ L s j m) ∧ (∀ s j, (j < s ∨ s + D < j) → L s j = 0) ∧
      (∀ s m, ∑ j ∈ Finset.Icc s (s + D), L s j m = (if s < K then e else 0) * g_hi) ∧
      ∀ X : ℕ → Unit → ℝ, X 0 = 0 →
        (∀ t, X (t + 1) = (Matrix.of fun _ _ : Unit => 1 - r_lo) *ᵥ X t + ∑ s ∈ Finset.range (t + 1), L s t) →
          xstar < X K () := by
  sorry

end Scalar

/-! ## C. Proposition 10.17(2): the worked recovery counts by a draw -/

section Recovery

open Veil.Guarantee3

/-- (helper) A sequence valid for every `n` at once at level `1/1000` never lies below `1/1000` at draw `0`. -/
theorem not_below_at_zero (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (hV : AnytimeValid (1 / 1000) U)
    (r : ℕ → Bool) : ¬ U 0 r < 1 / 1000 := by
  sorry

/-- (helper) After an event at the first draw and none after it, the record holds one event by every draw `m > 0`. -/
theorem evCount_first (h : ℕ → Bool) (h0 : h 0 = true) (hrest : ∀ i, 0 < i → h i = false) (m : ℕ) (hm : 0 < m) :
    evCount h m = 1 := by
  sorry

/-- (helper) Recovery by draw `m ≤ M` costs at least recovery at draw `M`: if the bound lies below `1/1000` at some
draw `m ≤ M` after an event at the first draw, then `(1 − x)^N ≤ δ − x (1 − x)^(M − 1)` at `x = δ = 1/1000`. -/
theorem recovery_by (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (hV : AnytimeValid (1 / 1000) U) (N : ℕ)
    (hclean : U N (fun _ => false) < 1 / 1000) (h : ℕ → Bool) (h0 : h 0 = true) (hrest : ∀ i, 0 < i → h i = false)
    (M m : ℕ) (hmM : m ≤ M) (hr : U m h < 1 / 1000) :
    (1 - (1 : ℝ) / 1000) ^ N ≤ 1 / 1000 - 1 / 1000 * (1 - 1 / 1000) ^ (M - 1) := by
  sorry

set_option maxRecDepth 200000 in
/-- **Proposition 10.17(2) at the worked values, by a draw.** At `x = δ = 1/1000`, a sequence valid for every `n` at
once that lies below `x` on the clean record at `N` and, after an event at the first draw and none after it, lies
below `x` at some draw no later than `100` (resp. `2,000`) has `N ≥ 9,265` (resp. `N ≥ 7,050`). An earlier draw costs
at least as many clean draws as a later one. -/
theorem recovery_counts_by (U : ℕ → (ℕ → Bool) → ℝ) (hU : Adapted U) (hV : AnytimeValid (1 / 1000) U) (N : ℕ)
    (hclean : U N (fun _ => false) < 1 / 1000) (h : ℕ → Bool) (h0 : h 0 = true) (hrest : ∀ i, 0 < i → h i = false) :
    (∀ m ≤ 100, U m h < 1 / 1000 → 9265 ≤ N) ∧ (∀ m ≤ 2000, U m h < 1 / 1000 → 7050 ≤ N) := by
  sorry

end Recovery

/-! ## D. Section 7: the Neyman–Pearson power where the scans start -/

section NeymanPearson

open Veil.Leftovers Veil.MeasuredIII

/-- (helper) The threshold test that certifies on at most `c` events has chance `P(Bin(n, x) ≤ c)` at every rate. -/
theorem threshold_exp_cdf (n c : ℕ) (hc : c < n) (x : ℝ) :
    npExp n x (npThreshold (c + 1) 0) = binCdf n x c := by
  sorry

/-- (helper) **The Neyman–Pearson power is at most a distribution function.** Let `0 ≤ p ≤ x₀`, `0 < x₀ < 1`,
`δ ≥ 0`, `c < n`. If `δ ≤ P(Bin(n, x₀) ≤ c)`, every randomized level-`δ` test of the count has power at most
`P(Bin(n, p) ≤ c)` at the rate `p`. -/
theorem npPower_le_cdf (n c : ℕ) (hc : c < n) {p x0 δ : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x0) (hx0 : 0 < x0)
    (hx1 : x0 < 1) (hδ0 : 0 ≤ δ) (hδ : δ ≤ binCdf n x0 c) : npPower n x0 δ p ≤ binCdf n p c := by
  sorry

/-- (helper) A lower bound on `P(Bin(n, a/b) ≤ y)` checked in natural numbers. -/
theorem cdf_ge_of_nat (n a b y d : ℕ) (hab : a < b) (hd : 0 < d) (h : b ^ n ≤ d * (cdfIter n a (b - a) y).2) :
    1 / (d : ℝ) ≤ binCdf n ((a : ℝ) / b) y := by
  sorry

/-- (helper) An upper bound on `P(Bin(n, a/b) ≤ y)` checked in natural numbers. -/
theorem cdf_lt_of_nat (n a b y wn wd : ℕ) (hab : a < b) (hwd : 0 < wd)
    (h : wd * (cdfIter n a (b - a) y).2 < wn * b ^ n) : binCdf n ((a : ℝ) / b) y < (wn : ℝ) / wd := by
  sorry

set_option maxRecDepth 200000 in
/-- **Section 7, the Neyman–Pearson power where the scans start (`examples/power_minima.py`).** With the true rate
`p = 1/100` and level `δ_s = 1/6000`, the randomized Neyman–Pearson test of the count has power under `0.8` at
`2,000` plants for `x₀ = 2/100` (at most `P(Bin(2000, 1/100) ≤ 20)`, as `P(Bin(2000, 2/100) ≤ 20) ≥ δ_s`) and at
`8,000` plants for `x₀ = 15/1000` (at most `P(Bin(8000, 1/100) ≤ 83)`). -/
theorem np_power_at_start :
    npPower 2000 (2 / 100) (1 / 6000) (1 / 100) < 4 / 5 ∧ npPower 8000 (15 / 1000) (1 / 6000) (1 / 100) < 4 / 5 := by
  sorry

/-- **Section 7, below the counts the scans check, the power stays under `0.8`.** At every count `n ≤ 2,000`
(for `x₀ = 2/100`) and every `n ≤ 8,000` (for `x₀ = 15/1000`), with `p = 1/100` and `δ_s = 1/6000`, both the
randomized Neyman–Pearson test and the exact test have power under `0.8` (`np_power_at_start` with
`Veil.Leftovers.np_below_stays_below`). -/
theorem np_stays_below_at_start :
    (∀ n ≤ 2000, npPower n (2 / 100) (1 / 6000) (1 / 100) < 4 / 5 ∧
      testPower n (2 / 100) (1 / 6000) (1 / 100) < 4 / 5) ∧
    (∀ n ≤ 8000, npPower n (15 / 1000) (1 / 6000) (1 / 100) < 4 / 5 ∧
      testPower n (15 / 1000) (1 / 6000) (1 / 100) < 4 / 5) := by
  sorry

end NeymanPearson

/-! ## E. Supplement Section S10, measurement 6: where the power at `1/50` dips below `0.8` -/

section Dips

open Veil.Leftovers Veil.MeasuredIII

/-- (helper) The checks below `0.8` from `3,581` to `3,632` (`65` removals do not certify). -/
theorem dipScan_1 : lowScan 250000 24163029 6000 1 50 (2 ^ 700) 3581 (List.replicate 52 65) = true := by
  sorry

/-- (helper) The checks below `0.8` from `3,653` to `3,684` (`66` removals do not certify). -/
theorem dipScan_2 : lowScan 250000 24163029 6000 1 50 (2 ^ 700) 3653 (List.replicate 32 66) = true := by
  sorry

/-- (helper) The checks below `0.8` from `3,726` to `3,737` (`67` removals do not certify). -/
theorem dipScan_3 : lowScan 250000 24163029 6000 1 50 (2 ^ 700) 3726 (List.replicate 12 67) = true := by
  sorry

/-- (helper) The checks at least `0.8` from `3,633` to `3,652` (`66` removals certify). -/
theorem dipHigh_1 :
    (List.range' 3633 20).all (fun n => highCheck 250000 24163029 6000 1 50 (2 ^ 700) n 66) = true := by
  sorry

/-- (helper) The checks at least `0.8` from `3,685` to `3,725` (`67` removals certify). -/
theorem dipHigh_2 :
    (List.range' 3685 41).all (fun n => highCheck 250000 24163029 6000 1 50 (2 ^ 700) n 67) = true := by
  sorry

/-- (helper) The check at least `0.8` at `3,738` (`68` removals certify). -/
theorem dipHigh_3 : highCheck 250000 24163029 6000 1 50 (2 ^ 700) 3738 68 = true := by
  sorry

/-- (helper) A run of passing checks at least `0.8`. -/
theorem high_of_all (n0 k t n : ℕ)
    (h : (List.range' n0 k).all (fun n => highCheck 250000 24163029 6000 1 50 (2 ^ 700) n t) = true)
    (h1 : n0 ≤ n) (h2 : n < n0 + k) : 4 / 5 ≤ klPower n remNeed (1 / 6000) (1 / 50) := by
  sorry

/-- (helper) A run of passing checks below `0.8`. -/
theorem low_of_scan (n0 n : ℕ) (L : List ℕ) (h0 : 0 < n0)
    (h : lowScan 250000 24163029 6000 1 50 (2 ^ 700) n0 L = true) (h1 : n0 ≤ n) (h2 : n < n0 + L.length) :
    klPower n remNeed (1 / 6000) (1 / 50) < 4 / 5 := by
  sorry

/-- **Measurement 6 of Section S10, where the power at `1/50` falls below `0.8` (`examples/extra_counts.py`).** With
the need `250000/24163029` certified by the KL lower confidence bound at `δ_s = 1/6000` and a true removal chance
`1/50`, the power is below `0.8` at every count from `3,581` to `3,632`, from `3,653` to `3,684` and from `3,726` to
`3,737` (`96` counts), and at least `0.8` at every count from `3,633` to `3,652` and from `3,685` to `3,725`, and at
`3,738`. -/
theorem worked_removal_dips :
    (∀ n, 3581 ≤ n → n ≤ 3632 → klPower n remNeed (1 / 6000) (1 / 50) < 4 / 5) ∧
    (∀ n, 3633 ≤ n → n ≤ 3652 → 4 / 5 ≤ klPower n remNeed (1 / 6000) (1 / 50)) ∧
    (∀ n, 3653 ≤ n → n ≤ 3684 → klPower n remNeed (1 / 6000) (1 / 50) < 4 / 5) ∧
    (∀ n, 3685 ≤ n → n ≤ 3725 → 4 / 5 ≤ klPower n remNeed (1 / 6000) (1 / 50)) ∧
    (∀ n, 3726 ≤ n → n ≤ 3737 → klPower n remNeed (1 / 6000) (1 / 50) < 4 / 5) ∧
    4 / 5 ≤ klPower 3738 remNeed (1 / 6000) (1 / 50) := by
  sorry

end Dips

/-! ## F. Appendix D: the kernel events of the log -/

section AppB

open Veil.BottleneckII

/-- **Appendix D's log has `60` kernel events.** Of the `78` entries of `appBLog`, `60` are events of the kernel
(`kernelEvents`, the five round openings, `52` admissions and the referral, resolution and exit of T3's case), and the
other `18` (the eleven registrations, the desk's refusal, the certificate's failure, the forfeit and T3's four case
records) are not. -/
theorem appB_kernel_events :
    (kernelEvents appBLog).length = 60 ∧ appBLog.length - (kernelEvents appBLog).length = 18 ∧
    ((kernelEvents appBLog).filter (fun e => match e with | .newRound .. => true | _ => false)).length = 5 ∧
    ((kernelEvents appBLog).filter (fun e => match e with | .admit .. => true | _ => false)).length = 52 := by
  sorry

end AppB

end

end Veil.Review11
