/-
veil: release 55, how long a gate can last, continued: the mean wait for a run of failures, a common cause, the paper's
example, and limits on what may be said (the text after Proposition 11.24). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/JoinedLawII.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.JoinedLaw

/-!
# Veil.JoinedLawII: how long a run of failures takes, common causes, and limits on what may be said

It continues `Veil.JoinedLaw` and stands behind the text after Proposition 11.24 of version 5.

1. `mean_wait`, `mean_wait_real`: a gate goes down with chance `p` after a round in which it was up and with chance `r`
   after a round in which it was down. The first run of `N` failures ends, on average, after
   `(1 / p + (1 - r ^ (N - 1)) / (1 - r)) / r ^ (N - 1)` rounds. `wait_same`: at `r = p` this is the formula of
   `Veil.RecoveringII.mean_wait_run_real`. `wait_figures`: the two figures in the text.
2. `common_cause`, `common_cause_iff`: with `c ≤ R t ≤ 1` the sum of Proposition 11.24(c) lies between
   `c ^ (N - 1) ∑ p t` and `∑ p t`, so it is finite exactly when `∑ p t` is.
3. `half_threshold`: with `x₀ = b = x / 2` and recovery of a tenth, `N = 2`, and `G = 42` is a clear time.
4. Limits on the text. `headroom_decides`: behind one gate, harm is certain at one threshold, and at a higher one it
   comes with chance at most `1/2`. `falling_dose_settles`: if recovery goes on in failed rounds, work that falls to
   zero stops crossing in the end, whatever its constant. `no_finite_bound_from_record`: the statement on drills for a
   bound on how long a failure lasts, and not on its chance to last.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
open Veil.JoinedLaw

namespace Veil.JoinedLawII

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. The mean wait for a run of failures -/

/-- The number of rounds up to and including the end of the first run of `N` failures in a row, and `∞` if there is no
such run. -/
noncomputable def waitRun (F : ℕ → Set Ω) (N : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (s : ℕ) (_ : ∀ i < N, ω ∈ F (s + i)), ((s + N : ℕ) : ℝ≥0∞)

omit mΩ in
/-- (helper) The wait is the number of `m` such that no run is complete within the first `m` rounds. -/
theorem waitRun_eq_tsum (F : ℕ → Set Ω) (N : ℕ) (ω : Ω) :
    waitRun F N ω = ∑' m, ((RunBy F N m)ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  sorry

/-- (helper) An exact conditional chance on `C`, on sets. -/
theorem cond_eq_set {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {B C : Set Ω} (hB : MeasurableSet B) {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ ω ∂μ, ω ∈ C → (μ⟦B | m⟧) ω = c) {A : Set Ω}
    (hA : MeasurableSet[m] A) (hAC : A ⊆ C) : μ (A ∩ B) = ENNReal.ofReal c * μ A := by
  sorry

/-- (helper) After `m` rounds no run is complete, and the last round, if there was one, had the gate up. -/
def Fresh (F : ℕ → Set Ω) (N m : ℕ) : Set Ω := {ω | ω ∉ RunBy F N m ∧ ∀ s, s + 1 = m → ω ∉ F s}

/-- (helper) After `M` rounds no run is complete, and the last `k` rounds, and no more, had the gate down. -/
def Streak (F : ℕ → Set Ω) (N k M : ℕ) : Set Ω := {ω | ∃ m, m + k = M ∧ ω ∈ Fresh F N m ∧ ∀ i < k, ω ∈ F (m + i)}

omit mΩ in
/-- (helper) A streak of length `k` began `k` rounds ago. -/
theorem streak_shift (F : ℕ → Set Ω) (N k m : ℕ) :
    Streak F N k (m + k) = Fresh F N m ∩ {ω | ∀ i < k, ω ∈ F (m + i)} := by
  sorry

omit mΩ in
/-- (helper) No streak is longer than the number of rounds so far. -/
theorem streak_empty (F : ℕ → Set Ω) (N : ℕ) {k M : ℕ} (h : M < k) : Streak F N k M = ∅ := by
  sorry

/-- (helper) That a new run may begin at round `m` is known before round `m`. -/
theorem measurableSet_fresh (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t))
    (N m : ℕ) : MeasurableSet[ℱ m] (Fresh F N m) := by
  sorry

/-- (helper) The length of the present streak is an event. -/
theorem measurableSet_streak (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t))
    (N k M : ℕ) : MeasurableSet (Streak F N k M) := by
  sorry

omit mΩ in
/-- (helper) While no run is complete, exactly one streak of fewer than `N` failures is under way. -/
theorem no_run_eq_streaks (F : ℕ → Set Ω) {N : ℕ} (M : ℕ) :
    (RunBy F N M)ᶜ = ⋃ k ∈ range N, Streak F N k M := by
  sorry

omit mΩ in
/-- (helper) Two different streaks are not under way at once. -/
theorem streak_disjoint (F : ℕ → Set Ω) (N M : ℕ) {j k : ℕ} (h : j < k) :
    Disjoint (Streak F N j M) (Streak F N k M) := by
  sorry

omit mΩ in
/-- (helper) If a run ever comes, the first one starts from a fresh state, at exactly one time. -/
theorem first_run_fresh (F : ℕ → Set Ω) {N : ℕ} (hN : 1 ≤ N) :
    {ω | ∃ s, ∀ i < N, ω ∈ F (s + i)} = ⋃ m, Fresh F N m ∩ {ω | ∀ i < N, ω ∈ F (m + i)} := by
  sorry

omit mΩ in
/-- (helper) The first run ends in one round only. -/
theorem first_run_disjoint (F : ℕ → Set Ω) (N : ℕ) :
    Pairwise (Function.onFun Disjoint fun m => Fresh F N m ∩ {ω | ∀ i < N, ω ∈ F (m + i)}) := by
  sorry

/-- (helper) From a failed round, `k` more follow at once with chance exactly `r ^ k`. -/
theorem down_chance [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℝ}
    (hF : FailsExactly μ ℱ F (fun _ => p) fun _ => r) (hr : 0 ≤ r) : ∀ k s A, MeasurableSet[ℱ (s + 1)] A →
      A ⊆ F s → μ (A ∩ {ω | ∀ i < k, ω ∈ F (s + 1 + i)}) = ENNReal.ofReal r ^ k * μ A := by
  sorry

/-- (helper) From a fresh state, `k + 1` failures follow at once with chance exactly `p r ^ k`. -/
theorem fresh_chance [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℝ}
    (hF : FailsExactly μ ℱ F (fun _ => p) fun _ => r) (hp : 0 ≤ p) (hr : 0 ≤ r) (N k m : ℕ) :
    μ (Fresh F N m ∩ {ω | ∀ i < k + 1, ω ∈ F (m + i)})
      = ENNReal.ofReal p * ENNReal.ofReal r ^ k * μ (Fresh F N m) := by
  sorry

/-- **The mean wait for a run of failures.** Given every past, the gate goes down with chance `p > 0` after a round in
which it was up, and in the first round, and with chance `r > 0` after a round in which it was down. The mean number of
rounds up to and including the end of the first `n + 1` failures in a row is
`(1 / p + (1 + r + ⋯ + r ^ (n - 1))) / r ^ n`. Here `r = 1` is allowed. -/
theorem mean_wait [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℝ}
    (hF : FailsExactly μ ℱ F (fun _ => p) fun _ => r) (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (n : ℕ) :
    ∫⁻ ω, waitRun F (n + 1) ω ∂μ = ENNReal.ofReal ((1 / p + ∑ i ∈ range n, r ^ i) / r ^ n) := by
  sorry

/-- **The mean wait, in closed form.** For `0 < p ≤ 1` and `0 < r < 1`, the first run of `N ≥ 1` failures ends after
`(1 / p + (1 - r ^ (N - 1)) / (1 - r)) / r ^ (N - 1)` rounds on average. -/
theorem mean_wait_real [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℝ}
    (hF : FailsExactly μ ℱ F (fun _ => p) fun _ => r) (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hr1 : r < 1) {N : ℕ}
    (hN : 1 ≤ N) :
    ∫⁻ ω, waitRun F N ω ∂μ = ENNReal.ofReal ((1 / p + (1 - r ^ (N - 1)) / (1 - r)) / r ^ (N - 1)) := by
  sorry

/-- When a failure is no likelier after a failure, this is the formula for independent rounds. -/
theorem wait_same {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (1 / q + (1 - q ^ n) / (1 - q)) / q ^ n = (1 - q ^ (n + 1)) / (q ^ (n + 1) * (1 - q)) := by
  sorry

/-- The figures in the text: at `p = 1/100` and `N = 11`, exactly `104,446` rounds if a failure is as likely as not to
last another round, and between `1.01 × 10 ^ 22` and `1.02 × 10 ^ 22` if failures are independent. -/
theorem wait_figures :
    (1 / (1 / 100) + (1 - (1 / 2) ^ 10) / (1 - 1 / 2)) / (1 / 2) ^ 10 = (104446 : ℝ) ∧
    (1.01e22 : ℝ) < (1 / (1 / 100) + (1 - (1 / 100) ^ 10) / (1 - 1 / 100)) / (1 / 100) ^ 10 ∧
    (1 / (1 / 100) + (1 - (1 / 100) ^ 10) / (1 - 1 / 100)) / (1 / 100) ^ 10 < (1.02e22 : ℝ) := by
  sorry

/-! ### 2. A common cause -/

/-- **A cause that lasts is charged like harm at once.** If the chance `R t` of another failure stays between `c` and
`1`, the sum of Proposition 11.24(c) lies between `c ^ (N - 1) ∑ p t` and `∑ p t`. The sums may be infinite. -/
theorem common_cause (p R : ℕ → ℝ) (c : ℝ) (hp : ∀ t, 0 ≤ p t) (hc : 0 ≤ c) (hcR : ∀ t, c ≤ R t) (hR : ∀ t, R t ≤ 1)
    (N : ℕ) : ENNReal.ofReal (c ^ (N - 1)) * ∑' t, ENNReal.ofReal (p t) ≤ ∑' t, ENNReal.ofReal (p t * R t ^ (N - 1)) ∧
      ∑' t, ENNReal.ofReal (p t * R t ^ (N - 1)) ≤ ∑' t, ENNReal.ofReal (p t) := by
  sorry

/-- **So for every `c > 0` its sum is finite exactly when `∑ p t` is**, whatever `N` is. -/
theorem common_cause_iff (p R : ℕ → ℝ) (c : ℝ) (hp : ∀ t, 0 ≤ p t) (hc : 0 < c) (hcR : ∀ t, c ≤ R t)
    (hR : ∀ t, R t ≤ 1) (N : ℕ) : (Summable fun t => p t * R t ^ (N - 1)) ↔ Summable p := by
  sorry

/-! ### 3. The example in the text -/

/-- **The example with `x₀ = b = x / 2` and recovery of a tenth.** The harm needs two failures, and `G = 42` is a clear
time. The window behind it is `K = 43`, the least one that the condition allows. -/
theorem half_threshold {x : ℝ} (hx : 0 < x) :
    Needs (1 / 10) (x / 2) (x / 2) x 2 ∧ ClearTime (1 / 10) (x / 2) (x / 2) x 2 (42 : ℕ) ∧
      x - x / 2 < (x / 2 - 1 / 10 * (x / 2)) * (wSum (1 - 1 / 10) (2 - 1) + (1 - 1 / 10) ^ 42 / (1 / 10)) := by
  sorry

/-! ### 4. Limits on what may be said -/

/-- **Headroom can decide what lasts.** One gate, which fails in round `t` with chance `1 / (t + 3)`, whatever came
before. The stock recovers two thirds a round, starts at `3`, and takes in `8` in a failed round. The level passes `8`,
almost surely. It ever passes `10` with chance at most `1/2`. Neither threshold is passive. -/
theorem headroom_decides (p : ℕ → ℝ) (hpdef : p = fun t : ℕ => 1 / ((t : ℝ) + 3)) :
    FailsExactly draws before (gate p p) p p ∧
      (∀ᵐ ω ∂draws, ∃ t, 8 < lev (2 / 3) 3 8 (downs (gate p p) ω) t) ∧
      draws {ω | ∃ t, 10 < lev (2 / 3) 3 8 (downs (gate p p) ω) t} ≤ ENNReal.ofReal (1 / 2) := by
  sorry

/-- **If recovery goes on in failed rounds, falling work settles, whatever its constant.** Let every round, failed ones
included, recover at least the share `ϱ > 0`. Let a round with the gate up add at most `ϱ x₀`, with `0 < x₀ < x`, and a
failed round `t` at most `c / ln t`. Then from some round on the level never passes `x`, for every `c` and every set of
failed rounds. So "again and again" for a large `c` needs failed rounds without recovery. -/
theorem falling_dose_settles {ϱ x₀ x c : ℝ} (h0 : 0 < ϱ) (h1 : ϱ ≤ 1) (hx0 : 0 < x₀) (hx : x₀ < x) (D : Set ℕ)
    (X y : ℕ → ℝ) (hX : ∀ t, X (t + 1) ≤ (1 - ϱ) * X t + y t) (hup : ∀ t ∉ D, y t ≤ ϱ * x₀)
    (hdown : ∀ t ∈ D, y t ≤ c / Real.log t) : ∀ᶠ t in atTop, X t ≤ x := by
  sorry

/-- **No bound from a record on how long a failure lasts.** `last w` is the quantity to be bounded in the world `w`, in
any order with a greatest element: for example the greatest number of rounds that a real failure can last, with `⊤` for
"without end". If each world of the class has another with the same law of the record and `last = ⊤`, then a bound that
is wrong with chance at most `δ` in every world is finite with chance at most `δ` in every world. -/
theorem no_finite_bound_from_record {W 𝓡 α : Type*} [MeasurableSpace 𝓡] [Preorder α] [OrderTop α] (P : W → Measure 𝓡)
    (last : W → α) (hw : ∀ w, ∃ w', P w' = P w ∧ last w' = ⊤) (L : 𝓡 → α) (δ : ℝ≥0∞)
    (hL : ∀ w, P w {y | L y < last w} ≤ δ) (w : W) : P w {y | L y < ⊤} ≤ δ := by
  sorry

end Veil.JoinedLawII
