/-
veil: release 55, harm that recovers: what no sample shows, recovery built by an enforced term, and how long a gate
that sometimes fails lasts (Propositions 11.22 and 11.23, and the text after 11.24). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/RecoveringII.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.RecoveringII: what testing cannot show about harm that recovers, recovery by construction, and headroom

Version 5's numbers. It continues `Veil.Recovering` and does not import it.

1. Runs: `mean_wait_run`, `mean_wait_run_real`: with independent rounds that each fail with chance `q`, the mean wait
   for `n` failures in a row is `(1 - q^n) / (q^n (1 - q))`, by an exact renewal equation (`renewal`). `run_certain`,
   `runs_recur`: the run comes, and infinitely often. `no_run_by`: by round `T` it has not come, with chance at least
   `1 - T q^n`. (`Veil.JoinedLawII.mean_wait_real` is the case in which a failure can make the next one likelier.)
2. Proposition 11.22: `no_sample_certifies`, `no_sample_certifies_concrete`: `n` clean units with chance exactly `α`, and
   constant work still crosses for certain. `one_law_defeats_every_bound`: one law does this for every bound,
   threshold, and size of work. `no_test_certifies`, `perfect_record_misleads`, `certificate_limit`,
   `open_ended_test_limit`: the same for any test at all, fixed or open-ended. `mean_wait_large_dose`,
   `mean_wait_bounds`: the date.
3. Proposition 11.23(b): `term_safe_iff`, `constant_work_iff`, `varying_terms_safe`: with at most `νbar` a unit and an
   enforced term `D`, constant work is safe on every path exactly up to `x / (νbar D)`.
4. Proposition 11.23(a), the gate that meters and expires: `gated_holds`, `gate_never_refuses`,
   `gate_admits_constant_work`. The last sentence of 11.23, on what other sources add, is not here.
5. A gate that sometimes fails: `over_needs_run`, `headroom_buys_time`, `headroom_never_forever`.
6. Headroom that grows, the second remedy named after Proposition 11.24: `headroom_summable`, `growing_headroom`,
   `slow_headroom_fails`: `ln t / ln (1/q)` rounds is the exact rate. `log_decline_closes_gap`, `log_decline_too_large`:
   work that falls like `c / ln t` closes the gap below `c = H ln (1/q)` and does not above it.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.RecoveringII

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. Runs and the wait for the first one -/

/-- No run of `n` consecutive rounds, all in `F`, is complete within the first `m` rounds (rounds `0, …, m − 1`). -/
def noRun (F : ℕ → Set Ω) (n m : ℕ) : Set Ω := {ω | ∀ s, s + n ≤ m → ∃ i < n, ω ∉ F (s + i)}

/-- The number of rounds up to and including the end of the first run of `n` consecutive rounds that are all in `F`:
the least `s + n` with rounds `s, …, s + n − 1` all in `F`, and `∞` if there is no such run. -/
noncomputable def waitRun (F : ℕ → Set Ω) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨅ (s : ℕ) (_ : ∀ i < n, ω ∈ F (s + i)), ((s + n : ℕ) : ℝ≥0∞)

omit mΩ in
/-- (helper) The later the round, the fewer paths have had no run. -/
theorem noRun_antitone (F : ℕ → Set Ω) (n : ℕ) : Antitone (noRun F n) := by
  sorry

omit mΩ in
/-- (helper) No run of `n` is complete before `n` rounds have passed. -/
theorem noRun_of_lt (F : ℕ → Set Ω) {n m : ℕ} (h : m < n) : noRun F n m = Set.univ := by
  sorry

omit mΩ in
/-- (helper) The first `m` rounds decide whether a run was complete within them. -/
theorem noRun_past (F : ℕ → Set Ω) (n m k : ℕ) (hmk : m ≤ k) :
    MeasurableSet[MeasurableSpace.generateFrom {t | ∃ i ∈ Set.Iio k, F i = t}] (noRun F n m) := by
  sorry

/-- (helper) What the rounds before `k` decide is measurable. -/
theorem past_le (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (k : ℕ) :
    MeasurableSpace.generateFrom {t | ∃ i ∈ Set.Iio k, F i = t} ≤ mΩ := by
  sorry

/-- (helper) The event of having had no run is measurable. -/
theorem measurableSet_noRun (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (n m : ℕ) :
    MeasurableSet (noRun F n m) := by
  sorry

/-- (helper) An event decided by the rounds before `k` is independent of what happens in later rounds. -/
theorem past_inter_future (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (k : ℕ)
    (A : Set Ω) (hA : MeasurableSet[MeasurableSpace.generateFrom {t | ∃ i ∈ Set.Iio k, F i = t}] A)
    (J : Finset ℕ) (hJ : ∀ i ∈ J, k ≤ i) : μ (A ∩ ⋂ i ∈ J, F i) = μ A * ∏ i ∈ J, μ (F i) := by
  sorry

omit mΩ in
/-- (helper) **The renewal step on paths.** There was no run within the first `m` rounds and the next `n` rounds are
all in `F`, exactly when for some `j < n` the first run is complete after exactly `m + j + 1` rounds and the rest of
those `n` rounds are in `F` too. -/
theorem noRun_inter_run (F : ℕ → Set Ω) (n m : ℕ) :
    noRun F n m ∩ ⋂ i ∈ Finset.Ico m (m + n), F i
      = ⋃ j ∈ range n, ((noRun F n (m + j) \ noRun F n (m + j + 1)) ∩
          ⋂ i ∈ Finset.Ico (m + j + 1) (m + n), F i) := by
  sorry

/-- **The renewal equation.** With independent rounds, each in `F` with chance `q`: the chance of no run within `m`
rounds, times `q ^ n`, is the sum over `j < n` of the chance that the first run is complete after exactly
`m + j + 1` rounds, times `q ^ (n − 1 − j)`. -/
theorem renewal (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ≥0∞)
    (hq : ∀ i, μ (F i) = q) (n m : ℕ) :
    μ (noRun F n m) * q ^ n
      = ∑ j ∈ range n, μ (noRun F n (m + j) \ noRun F n (m + j + 1)) * q ^ (n - 1 - j) := by
  sorry

omit mΩ in
/-- (helper) The wait is the number of `m` such that no run is complete within the first `m` rounds. -/
theorem waitRun_eq_tsum (F : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    waitRun F n ω = ∑' m, (noRun F n m).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  sorry

/-- (helper) The wait is measurable. -/
theorem measurable_waitRun (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (n : ℕ) :
    Measurable (waitRun F n) := by
  sorry

/-- (helper) The mean wait is the sum over `m` of the chance of no run within `m` rounds. -/
theorem lintegral_waitRun (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (n : ℕ) :
    ∫⁻ ω, waitRun F n ω ∂μ = ∑' m, μ (noRun F n m) := by
  sorry

/-- **A run comes, and comes back.** Independent rounds, each in `F` with chance at least `p > 0`: almost surely, for
infinitely many `s`, rounds `s, …, s + n − 1` are all in `F`, however large `n` is. -/
theorem runs_recur (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (p : ℝ≥0∞)
    (hp : p ≠ 0) (hpF : ∀ i, p ≤ μ (F i)) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∃ᶠ s in atTop, ∀ i < n, ω ∈ F (s + i) := by
  sorry

/-- (helper) The chances that the first run is complete after exactly `j + 1`, `j + 2`, … rounds sum to one, for
`j < n`: a run is certain, and none is complete before round `n`. -/
theorem tsum_first_run (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ≥0∞)
    (hq0 : q ≠ 0) (hq : ∀ i, μ (F i) = q) (n j : ℕ) (hj : j < n) :
    ∑' m, μ (noRun F n (m + j) \ noRun F n (m + j + 1)) = 1 := by
  sorry

/-- **The mean wait for a run.** With independent rounds, each in `F` with chance `q > 0`, the mean number of rounds
up to and including the end of the first run of `n` is `(1 + q + … + q ^ (n − 1)) / q ^ n`. -/
theorem mean_wait_run (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ≥0∞)
    (hq0 : q ≠ 0) (hq : ∀ i, μ (F i) = q) (n : ℕ) :
    ∫⁻ ω, waitRun F n ω ∂μ = (∑ i ∈ range n, q ^ i) / q ^ n := by
  sorry

/-- **The mean wait for a run, in closed form.** For `0 < q < 1` it is `(1 − q ^ n) / (q ^ n (1 − q))`. -/
theorem mean_wait_run_real (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hq : ∀ i, μ (F i) = ENNReal.ofReal q) (n : ℕ) :
    ∫⁻ ω, waitRun F n ω ∂μ = ENNReal.ofReal ((1 - q ^ n) / (q ^ n * (1 - q))) := by
  sorry

/-- **The wait is finite, almost surely.** -/
theorem run_certain (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (p : ℝ≥0∞)
    (hp : p ≠ 0) (hpF : ∀ i, p ≤ μ (F i)) (n : ℕ) : ∀ᵐ ω ∂μ, waitRun F n ω < ⊤ := by
  sorry

/-- **A run by round `T` is unlikely while `T` is far below `q ^ (−n)`.** The chance that a run of `n ≥ 1` is
complete within the first `T` rounds is at most `(T + 1 − n) q ^ n`, and so at most `T q ^ n`. -/
theorem run_by_le (F : ℕ → Set Ω) (hind : iIndepSet F μ) (q : ℝ≥0∞) (hq : ∀ i, μ (F i) ≤ q) (n T : ℕ) :
    μ (noRun F n T)ᶜ ≤ ((T + 1 - n : ℕ) : ℝ≥0∞) * q ^ n := by
  sorry

/-- **No run for an enormous time.** The chance of no run of `n ≥ 1` within the first `T` rounds is at least
`1 − T q ^ n`. -/
theorem no_run_by (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq : ∀ i, μ (F i) ≤ ENNReal.ofReal q) (n T : ℕ) (hn : n ≠ 0) :
    1 - T * q ^ n ≤ μ.real (noRun F n T) := by
  sorry

/-- **The figures in the text.** At a failure chance of 1 in 100 a round, the mean wait
`(1 − q ^ n) / (q ^ n (1 − q))` is 100 rounds for a single failure, 1,010,100 for three in a row, and about
`1.01 × 10 ^ 22` for eleven in a row. -/
theorem wait_figures :
    (1 - (1 / 100 : ℝ) ^ 1) / ((1 / 100) ^ 1 * (1 - 1 / 100)) = 100 ∧
    (1 - (1 / 100 : ℝ) ^ 3) / ((1 / 100) ^ 3 * (1 - 1 / 100)) = 1010100 ∧
    (1 - (1 / 100 : ℝ) ^ 11) / ((1 / 100) ^ 11 * (1 - 1 / 100)) = 10101010101010101010100 := by
  sorry

/-! ### 2. No sample certifies a sure bound (Proposition 11.22) -/

/-- (helper) Independent doses of the law `ρ`: the events `D t ∈ S` are independent, each with the chance `ρ S`. -/
theorem dose_events (ρ : Measure ℝ≥0) (D : ℕ → Ω → ℝ≥0) (hm : ∀ t, Measurable (D t)) (hind : iIndepFun D μ)
    (hlaw : ∀ t, μ.map (D t) = ρ) (S : Set ℝ≥0) (hS : MeasurableSet S) :
    (∀ t, MeasurableSet (D t ⁻¹' S)) ∧ iIndepSet (fun t => D t ⁻¹' S) μ ∧ ∀ t, μ (D t ⁻¹' S) = ρ S := by
  sorry

/-- (helper) The chance that `n` tested doses are all in `S` is `ρ S ^ n`. -/
theorem chance_all_in (ρ : Measure ℝ≥0) (D : ℕ → Ω → ℝ≥0) (hm : ∀ t, Measurable (D t)) (hind : iIndepFun D μ)
    (hlaw : ∀ t, μ.map (D t) = ρ) (S : Set ℝ≥0) (hS : MeasurableSet S) (n : ℕ) :
    μ {ω | ∀ i < n, D i ω ∈ S} = ρ S ^ n := by
  sorry

/-- **A possible dose comes, and comes back.** Independent doses of one law: a set of positive chance is hit
infinitely often, almost surely. -/
theorem dose_recurs (ρ : Measure ℝ≥0) (D : ℕ → Ω → ℝ≥0) (hm : ∀ t, Measurable (D t)) (hind : iIndepFun D μ)
    (hlaw : ∀ t, μ.map (D t) = ρ) (S : Set ℝ≥0) (hS : MeasurableSet S) (hρ : ρ S ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, D t ω ∈ S := by
  sorry

/-- **Any level crosses.** Constant work of size `e` in every round meets independent doses of the law `ρ`, and some
dose above `x / e` is possible. Then any level `X` that counts at least the current round's harm, `X t ≥ e · D t`,
passes `x` in infinitely many rounds, almost surely, however fast it recovers. -/
theorem constant_work_crosses (ρ : Measure ℝ≥0) (D : ℕ → Ω → ℝ≥0) (hm : ∀ t, Measurable (D t))
    (hind : iIndepFun D μ) (hlaw : ∀ t, μ.map (D t) = ρ) (x e : ℝ≥0) (he : 0 < e) (hρ : ρ (Set.Ioi (x / e)) ≠ 0)
    (X : ℕ → Ω → ℝ≥0) (hX : ∀ t ω, e * D t ω ≤ X t ω) : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  sorry

/-- The level of constant work: round `s` does work `e` with dose `D s`, and the share `h k` of it is left `k` rounds
later. -/
noncomputable def doseLevel (h : ℕ → ℝ≥0) (e : ℝ≥0) (D : ℕ → Ω → ℝ≥0) (t : ℕ) (ω : Ω) : ℝ≥0 :=
  ∑ s ∈ range (t + 1), h (t - s) * (e * D s ω)

omit mΩ in
/-- (helper) A level in which a new dose counts in full is at least the current round's harm. -/
theorem le_doseLevel (h : ℕ → ℝ≥0) (h0 : h 0 = 1) (e : ℝ≥0) (D : ℕ → Ω → ℝ≥0) (t : ℕ) (ω : Ω) :
    e * D t ω ≤ doseLevel h e D t ω := by
  sorry

/-- The law of a rare large dose: `0` with chance `a`, and `B` with chance `1 − a`. -/
noncomputable def rareDose (a : ℝ) (B : ℝ≥0) : Measure ℝ≥0 :=
  ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal (1 - a) • Measure.dirac B

/-- (helper) `rareDose` is a probability law. -/
theorem rareDose_prob (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (B : ℝ≥0) : IsProbabilityMeasure (rareDose a B) := by
  sorry

/-- (helper) A dose is within any bound below `B` with chance `a`. -/
theorem rareDose_low (a : ℝ) (y B : ℝ≥0) (h : y < B) : rareDose a B (Set.Iic y) = ENNReal.ofReal a := by
  sorry

/-- (helper) A dose is above any level below `B` with chance `1 − a`. -/
theorem rareDose_high (a : ℝ) (y B : ℝ≥0) (h : y < B) : rareDose a B (Set.Ioi y) = ENNReal.ofReal (1 - a) := by
  sorry

/-- (helper) The chance `α ^ (1 / n)` of a clean unit is strictly between 0 and 1, and its `n`-th power is `α`. -/
theorem root_facts (n : ℕ) (hn : n ≠ 0) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    0 < α ^ (1 / (n : ℝ)) ∧ α ^ (1 / (n : ℝ)) < 1 ∧ (α ^ (1 / (n : ℝ))) ^ n = α := by
  sorry

/-- **No sample certifies a sure bound (Proposition 11.22).** Take any sample size `n ≥ 1`, any `α` in `(0, 1)`, any
bound `νbar`, any threshold `x`, and work of any constant size `e > 0`. Let doses be `B` with chance `1 − α ^ (1 / n)`
and `0` otherwise, with `B` above both `νbar` and `x / e`. Then `n` independent units are all within `νbar` with chance
exactly `α`. Yet when constant work is then done on that class, any level that counts at least each round's own harm
passes `x` in infinitely many rounds, almost surely. So the class passes the test and crosses with chance `α`. -/
theorem no_sample_certifies (n : ℕ) (hn : n ≠ 0) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (νbar x e B : ℝ≥0) (he : 0 < e)
    (hB1 : νbar < B) (hB2 : x / e < B) (D : ℕ → Ω → ℝ≥0) (hm : ∀ t, Measurable (D t)) (hind : iIndepFun D μ)
    (hlaw : ∀ t, μ.map (D t) = rareDose (α ^ (1 / (n : ℝ))) B) :
    μ {ω | ∀ i < n, D i ω ≤ νbar} = ENNReal.ofReal α ∧
    ∀ X : ℕ → Ω → ℝ≥0, (∀ t ω, e * D (n + t) ω ≤ X t ω) →
      (∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω) ∧
      μ {ω | (∀ i < n, D i ω ≤ νbar) ∧ ∃ t, x < X t ω} = ENNReal.ofReal α := by
  sorry

/-- **Such doses exist.** On the space of all sequences of doses, with the product measure, the coordinates are
independent, each with the law `ρ`. -/
theorem canonical_doses (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] :
    (∀ t : ℕ, Measurable fun ω : ℕ → ℝ≥0 => ω t) ∧
    iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ≥0) => ω t) (Measure.infinitePi fun _ : ℕ => ρ) ∧
    ∀ t : ℕ, (Measure.infinitePi fun _ : ℕ => ρ).map (fun ω => ω t) = ρ := by
  sorry

/-- **Proposition 11.22 with nothing left to assume.** For every sample size, `α`, bound, threshold, and size of work
there is a law of doses for which, on the product space, `n` tested units are all within the bound with chance exactly
`α`, and the level of constant work begun after the test passes the threshold in infinitely many rounds, almost surely,
whatever the course `h` of recovery, even if all of each dose is gone after one round. -/
theorem no_sample_certifies_concrete (n : ℕ) (hn : n ≠ 0) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (νbar x e : ℝ≥0)
    (he : 0 < e) : ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧
      Measure.infinitePi (fun _ : ℕ => ρ) {ω | ∀ i < n, ω i ≤ νbar} = ENNReal.ofReal α ∧
      ∀ h : ℕ → ℝ≥0, h 0 = 1 → ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => ρ),
        ∃ᶠ t in atTop, x < doseLevel h e (fun s (ω : ℕ → ℝ≥0) => ω (n + s)) t ω := by
  sorry

/-- A law of doses with no bound: `k + 1` with chance `2 ^ (−k−1)`. -/
noncomputable def wideDose : Measure ℝ≥0 :=
  Measure.sum fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ (k + 1) • Measure.dirac ((k : ℝ≥0) + 1)

/-- (helper) `wideDose` is a probability law. -/
instance wideDose_prob : IsProbabilityMeasure wideDose := by
  constructor
  simp only [wideDose, Measure.sum_apply _ MeasurableSet.univ, smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  simp_rw [pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- (helper) It is never zero. -/
theorem wideDose_zero : wideDose {0} = 0 := by
  sorry

/-- (helper) Every size of dose is possible. -/
theorem wideDose_high (y : ℝ≥0) : wideDose (Set.Ioi y) ≠ 0 := by
  sorry

/-- A dose of the law `ρ0` with chance `a`, and otherwise one of the law without a bound. -/
noncomputable def mixDose (a : ℝ) (ρ0 : Measure ℝ≥0) : Measure ℝ≥0 :=
  ENNReal.ofReal a • ρ0 + ENNReal.ofReal (1 - a) • wideDose

/-- (helper) `mixDose` is a probability law. -/
theorem mixDose_prob (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (ρ0 : Measure ℝ≥0) [IsProbabilityMeasure ρ0] :
    IsProbabilityMeasure (mixDose a ρ0) := by
  sorry

/-- (helper) Every size of dose is possible under it, however rare. -/
theorem mixDose_high (a : ℝ) (h1 : a < 1) (ρ0 : Measure ℝ≥0) (y : ℝ≥0) : mixDose a ρ0 (Set.Ioi y) ≠ 0 := by
  sorry

/-- **A law without a bound defeats every threshold.** If every size of dose is possible, then almost surely, for
every size of work `e > 0` and every threshold `x` at once, a single round's harm `e · D t` passes `x` in infinitely
many rounds. -/
theorem unbounded_crosses_all (ρ : Measure ℝ≥0) (hρ : ∀ y, ρ (Set.Ioi y) ≠ 0) (D : ℕ → Ω → ℝ≥0)
    (hm : ∀ t, Measurable (D t)) (hind : iIndepFun D μ) (hlaw : ∀ t, μ.map (D t) = ρ) :
    ∀ᵐ ω ∂μ, ∀ e : ℝ≥0, 0 < e → ∀ x, ∃ᶠ t in atTop, x < e * D t ω := by
  sorry

/-- **One law for every bound and every threshold.** There is a single law of doses under which `n` tested units are
all exactly zero with chance `α`, and constant work of any size at all passes every threshold infinitely often,
almost surely. -/
theorem one_law_defeats_every_bound (n : ℕ) (hn : n ≠ 0) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧
      Measure.infinitePi (fun _ : ℕ => ρ) {ω | ∀ i < n, ω i = 0} = ENNReal.ofReal α ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => ρ), ∀ e : ℝ≥0, 0 < e → ∀ x, ∃ᶠ t in atTop, x < e * ω t := by
  sorry

/-- (helper) If a law `ρ` is at least the share `c` of the law `ρ0`, then `n` independent draws from `ρ` have at least
the share `c ^ n` of the law of `n` independent draws from `ρ0`. -/
theorem pow_smul_pi_le (ρ0 ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ0] [IsProbabilityMeasure ρ] (c : ℝ≥0∞)
    (h : c • ρ0 ≤ ρ) (n : ℕ) :
    c ^ n • Measure.pi (fun _ : Fin n => ρ0) ≤ Measure.pi (fun _ : Fin n => ρ) := by
  sorry

/-- **No test tells a bounded law from an unbounded one.** A test sees `n` independent doses and certifies the class
with chance `φ` of what it saw. Take any law `ρ0`, however safe, and any `ε > 0`. There is a law under which every
size of dose is possible, so constant work of any size crosses every threshold with certainty, and which the test
certifies with chance at least `1 − ε` of the chance it gives `ρ0`. -/
theorem no_test_certifies (n : ℕ) (φ : (Fin n → ℝ≥0) → ℝ≥0∞) (ρ0 : Measure ℝ≥0) [IsProbabilityMeasure ρ0] (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) : ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧ (∀ y, ρ (Set.Ioi y) ≠ 0) ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => ρ), ∀ e : ℝ≥0, 0 < e → ∀ x, ∃ᶠ t in atTop, x < e * ω t) ∧
      ENNReal.ofReal (1 - ε) * ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ0)
        ≤ ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ) := by
  sorry

/-- (helper) `n` draws from the law that is always zero are the zero record. -/
theorem pi_dirac_zero (n : ℕ) :
    Measure.pi (fun _ : Fin n => Measure.dirac (0 : ℝ≥0)) = Measure.dirac fun _ => 0 := by
  sorry

/-- **Any test that can pass a perfect record.** If a test certifies the class with chance at least `α` whenever all
`n` observed doses are zero, then for every `ε > 0` it certifies, with chance at least `(1 − ε) α`, some class on which
constant work of any size crosses every threshold with certainty. -/
theorem perfect_record_misleads (n : ℕ) (φ : (Fin n → ℝ≥0) → ℝ≥0∞) (α : ℝ≥0∞) (hφ : α ≤ φ fun _ => 0) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) : ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => ρ), ∀ e : ℝ≥0, 0 < e → ∀ x, ∃ᶠ t in atTop, x < e * ω t) ∧
      ENNReal.ofReal (1 - ε) * α ≤ ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ) := by
  sorry

/-- **What a test of unsafe classes costs safe ones.** If a test certifies each class with unbounded doses with chance
at most `a`, then it certifies every class with chance at most `a`: the perfectly safe class, all of whose doses are
zero, included, so even a perfect record is certified with chance at most `a`. -/
theorem certificate_limit (n : ℕ) (φ : (Fin n → ℝ≥0) → ℝ≥0∞) (a : ℝ≥0∞)
    (h : ∀ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ → (∀ y, ρ (Set.Ioi y) ≠ 0) →
      ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ) ≤ a) :
    (∀ ρ0 : Measure ℝ≥0, IsProbabilityMeasure ρ0 → ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ0) ≤ a) ∧
      φ (fun _ => 0) ≤ a := by
  sorry

/-- (helper) The first `M` doses of the sequence are `M` independent draws. -/
theorem first_doses (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] (M : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ρ).map (fun ω (i : Fin M) => ω i) = Measure.pi fun _ : Fin M => ρ := by
  sorry

/-- **Testing for as long as one likes does not help.** A test looks at doses one after the other, and may certify the
class after any number `N` of them, when the record so far is in `A N`. If it ever certifies a class with unbounded
doses with chance at most `a`, then it ever certifies any class, however safe, with chance at most `a`. -/
theorem open_ended_test_limit (A : ∀ N : ℕ, Set (Fin N → ℝ≥0)) (hA : ∀ N, MeasurableSet (A N)) (a : ℝ≥0∞)
    (h : ∀ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ → (∀ y, ρ (Set.Ioi y) ≠ 0) →
      Measure.infinitePi (fun _ : ℕ => ρ) {ω | ∃ N, (fun i : Fin N => ω i) ∈ A N} ≤ a)
    (ρ0 : Measure ℝ≥0) [IsProbabilityMeasure ρ0] :
    Measure.infinitePi (fun _ : ℕ => ρ0) {ω | ∃ N, (fun i : Fin N => ω i) ∈ A N} ≤ a := by
  sorry

/-- **The mean wait for the dose the test missed.** With doses as in `no_sample_certifies`, the mean number of units up
to and including the first dose above `νbar` is `1 / p`, where `p = 1 − α ^ (1 / n)`. -/
theorem mean_wait_large_dose (n : ℕ) (hn : n ≠ 0) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (νbar B : ℝ≥0)
    (hB1 : νbar < B) (D : ℕ → Ω → ℝ≥0) (hm : ∀ t, Measurable (D t)) (hind : iIndepFun D μ)
    (hlaw : ∀ t, μ.map (D t) = rareDose (α ^ (1 / (n : ℝ))) B) :
    ∫⁻ ω, waitRun (fun t => {ω | νbar < D t ω}) 1 ω ∂μ = ENNReal.ofReal (1 / (1 - α ^ (1 / (n : ℝ)))) := by
  sorry

/-- **More tests push the date back in proportion, and never remove it.** The mean wait `1 / p` lies between
`n / ln (1 / α)` and `n / ln (1 / α) + 1`. -/
theorem mean_wait_bounds (n : ℕ) (hn : n ≠ 0) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    n / Real.log (1 / α) ≤ 1 / (1 - α ^ (1 / (n : ℝ))) ∧
    1 / (1 - α ^ (1 / (n : ℝ))) ≤ n / Real.log (1 / α) + 1 := by
  sorry

/-! ### 3. Recovery by construction (Proposition 11.23(b)) -/

/-- The level after round `t`: `y s k` is what round `s`'s work still contributes `k` rounds later. -/
def lvl (y : ℕ → ℕ → ℝ) (t : ℕ) : ℝ := ∑ k ∈ range (t + 1), y (t - k) k

/-- **At most the last `D` rounds count.** Each unit of work adds at most `νbar`, and nothing is left of it after `D`
rounds. Then the level is at most `νbar` times the work of the last `D` rounds, on every path. -/
theorem level_le_window (D : ℕ) (νbar : ℝ) (y : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (h1 : ∀ s k, k < D → y s k ≤ νbar * w s)
    (h2 : ∀ s k, D ≤ k → y s k ≤ 0) (t : ℕ) :
    lvl y t ≤ νbar * ∑ k ∈ range (min D (t + 1)), w (t - k) := by
  sorry

/-- **Which schedules of work are safe on every path.** Among effects that add at most `νbar` a unit and end within
`D` rounds, a schedule `w` keeps every level at most `x` if and only if `νbar` times the work of any `D` rounds in a
row is at most `x`. -/
theorem term_safe_iff (D : ℕ) (νbar : ℝ) (hν : 0 ≤ νbar) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s) (x : ℝ) :
    (∀ y : ℕ → ℕ → ℝ, (∀ s k, 0 ≤ y s k) → (∀ s k, y s k ≤ νbar * w s) → (∀ s k, D ≤ k → y s k = 0) →
      ∀ t, lvl y t ≤ x) ↔ ∀ t, νbar * ∑ k ∈ range (min D (t + 1)), w (t - k) ≤ x := by
  sorry

/-- **Constant work is safe up to `x / (νbar D)` (Proposition 11.23(b)).** On every path, in every round, the level of
constant work `e` is at most `νbar D e`. -/
theorem constant_work_safe (D : ℕ) (νbar e : ℝ) (hν : 0 ≤ νbar) (he : 0 ≤ e) (y : ℕ → ℕ → ℝ)
    (h1 : ∀ s k, k < D → y s k ≤ νbar * e) (h2 : ∀ s k, D ≤ k → y s k ≤ 0) (t : ℕ) :
    lvl y t ≤ νbar * D * e := by
  sorry

/-- **And no more is safe.** If every unit's effect is exactly `νbar` for `D ≥ 1` rounds, constant work `e` is at level
`νbar D e` in every round from round `D − 1` on, so any `e` with `νbar D e > x` is over the threshold by then. -/
theorem constant_work_attains_level (D : ℕ) (νbar e : ℝ) (y : ℕ → ℕ → ℝ)
    (hy : ∀ s k, y s k = if k < D then νbar * e else 0) (t : ℕ) (ht : D ≤ t + 1) : lvl y t = νbar * D * e := by
  sorry

/-- **Proposition 11.23(b) as one statement.** With `D ≥ 1` and `νbar > 0`, constant work `e ≥ 0` keeps the level at
most `x` on every path if and only if `e ≤ x / (νbar D)`. -/
theorem constant_work_iff (D : ℕ) (hD : 1 ≤ D) (νbar e x : ℝ) (hν : 0 < νbar) (he : 0 ≤ e) :
    (∀ y : ℕ → ℕ → ℝ, (∀ s k, 0 ≤ y s k) → (∀ s k, y s k ≤ νbar * e) → (∀ s k, D ≤ k → y s k = 0) →
      ∀ t, lvl y t ≤ x) ↔ e ≤ x / (νbar * D) := by
  sorry

/-- **Terms may differ.** Round `s` makes the admissions `Adm s`. Admission `j` is metered at `a j`, contributes at most
that, and ends after its own term `d j ≤ D`. If each round's metered amounts add up to at most `νbar e`, the level is
at most `νbar D e` in every round, on every path. -/
theorem varying_terms_safe {ι : Type*} (Adm : ℕ → Finset ι) (a : ι → ℝ) (d : ι → ℕ) (y : ι → ℕ → ℝ) (D : ℕ)
    (νbar e : ℝ) (hν : 0 ≤ νbar) (he : 0 ≤ e) (hd : ∀ j, d j ≤ D) (h1 : ∀ j k, y j k ≤ a j)
    (h2 : ∀ j k, d j ≤ k → y j k ≤ 0) (h3 : ∀ s, ∑ j ∈ Adm s, a j ≤ νbar * e) (t : ℕ) :
    lvl (fun s k => ∑ j ∈ Adm s, y j k) t ≤ νbar * D * e := by
  sorry

/-! ### 4. The gate that meters and expires (Proposition 11.23(a)) -/

/-- The amount on the gate's books at round `t` from its first `i` admissions: admission `j` was made in round `τ j`,
metered at `g j`, and is on the books for `d j` rounds. -/
def booked (τ d : ℕ → ℕ) (g : ℕ → ℝ) (i t : ℕ) : ℝ := ∑ j ∈ range i, if t < τ j + d j then g j else 0

/-- **The gate holds the level.** Requests come one at a time, any number in a round and in any order of terms. The gate
admits an amount `g i ≥ 0` only if what is on its books plus `g i` is at most `x`, and otherwise admits nothing. Then
the books never exceed `x`, in any round, on any path. -/
theorem gate_books_le (τ d : ℕ → ℕ) (g : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x) (hg : ∀ i, 0 ≤ g i)
    (hgate : ∀ i, g i = 0 ∨ booked τ d g i (τ i) + g i ≤ x) :
    ∀ i t, (∀ j < i, τ j ≤ t) → booked τ d g i t ≤ x := by
  sorry

/-- **What is on the books bounds the harm.** If admission `j` contributes at most its metered amount while its term
runs, and nothing after it, then the true level from the first `i` admissions is at most `x` in every round. -/
theorem gate_holds (τ d : ℕ → ℕ) (g : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x) (hg : ∀ i, 0 ≤ g i)
    (hgate : ∀ i, g i = 0 ∨ booked τ d g i (τ i) + g i ≤ x) (y : ℕ → ℕ → ℝ) (h1 : ∀ j k, y j k ≤ g j)
    (h2 : ∀ j k, d j ≤ k → y j k ≤ 0) (i t : ℕ) (ht : ∀ j < i, τ j ≤ t) : ∑ j ∈ range i, y j (t - τ j) ≤ x := by
  sorry

/-- The gate itself: the request `r i` is admitted in full if what is on the books plus `r i` is at most `x`, and is
refused otherwise. -/
noncomputable def gated (x : ℝ) (τ d : ℕ → ℕ) (r : ℕ → ℝ) (i : ℕ) : ℝ :=
  if (∑ j : Fin i, if τ i < τ j + d j then gated x τ d r j else 0) + r i ≤ x then r i else 0
termination_by i
decreasing_by all_goals exact j.isLt

/-- (helper) The gate's rule, read off its books. -/
theorem gated_eq (x : ℝ) (τ d : ℕ → ℕ) (r : ℕ → ℝ) (i : ℕ) :
    gated x τ d r i = if booked τ d (gated x τ d r) i (τ i) + r i ≤ x then r i else 0 := by
  sorry

/-- **The gate works for every stream of requests (Proposition 11.23(a)).** Whatever is asked for, in whatever order,
with whatever terms, the level from what it admits is at most `x` in every round, on every path. -/
theorem gated_holds (x : ℝ) (hx : 0 ≤ x) (τ d : ℕ → ℕ) (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (y : ℕ → ℕ → ℝ)
    (h1 : ∀ j k, y j k ≤ gated x τ d r j) (h2 : ∀ j k, d j ≤ k → y j k ≤ 0) (i t : ℕ) (ht : ∀ j < i, τ j ≤ t) :
    ∑ j ∈ range i, y j (t - τ j) ≤ x := by
  sorry

/-- **It never refuses what fits.** Requests come in order of rounds, with terms at most `D ≥ 1`, and each round's
requests add up to at most `c`, where `D c ≤ x`. Then every request is admitted in full. With `c = νbar e`, this is
constant work of any size up to `x / (νbar D)`. -/
theorem gate_never_refuses (x c : ℝ) (τ d : ℕ → ℕ) (hτ : Monotone τ) (D : ℕ) (hD : 1 ≤ D) (hd : ∀ j, d j ≤ D)
    (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i u, ∑ j ∈ (range i).filter (fun j => τ j = u), r j ≤ c)
    (hx : D * c ≤ x) (i : ℕ) : gated x τ d r i = r i := by
  sorry

/-- **One request a round (Proposition 11.23(b)).** The gate admits constant work `e` in every round, forever, when `e
≤ x / (νbar D)`. -/
theorem gate_admits_constant_work (x νbar e : ℝ) (hν : 0 < νbar) (he : 0 ≤ e) (D : ℕ) (hD : 1 ≤ D)
    (d : ℕ → ℕ) (hd : ∀ j, d j ≤ D) (hx : e ≤ x / (νbar * D)) (i : ℕ) :
    gated x id d (fun _ => νbar * e) i = νbar * e := by
  sorry

/-! ### 5. A gate that sometimes fails -/

/-- **Only a long enough outage crosses.** After a round in which the gate works the level is at most `h`, and in a
round in which it fails at most `b ≥ 0` is added. If the level ever passes `h + n b`, the last `n + 1` rounds were all
failures. -/
theorem over_needs_run (X : ℕ → ℝ) (Fail : ℕ → Prop) (h b : ℝ) (hb : 0 ≤ b) (h0 : X 0 ≤ h)
    (h1 : ∀ t, ¬ Fail t → X (t + 1) ≤ h) (h2 : ∀ t, Fail t → X (t + 1) ≤ X t + b) :
    ∀ (n t : ℕ), h + n * b < X t → ∃ s : ℕ, s + (n + 1) = t ∧ ∀ i < n + 1, Fail (s + i) := by
  sorry

/-- **Headroom buys enormous time.** The gate fails in each round independently with chance `q` or less. Its headroom
covers `n` failed rounds in a row, `h + n b ≤ x`. Then the chance that the level has passed `x` by round `T` is at most
`T q ^ (n + 1)`. -/
theorem headroom_buys_time (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq : ∀ i, μ (F i) ≤ ENNReal.ofReal q) (X : ℕ → Ω → ℝ) (h b x : ℝ) (hb : 0 ≤ b)
    (h0 : ∀ ω, X 0 ω ≤ h) (h1 : ∀ t ω, ω ∉ F t → X (t + 1) ω ≤ h) (h2 : ∀ t ω, ω ∈ F t → X (t + 1) ω ≤ X t ω + b)
    (n : ℕ) (hx : h + n * b ≤ x) (T : ℕ) : μ.real {ω | ∃ t ≤ T, x < X t ω} ≤ T * q ^ (n + 1) := by
  sorry

/-- **And never forever.** If each failed round adds at least `b > 0` to a level that is never negative, then however
large the threshold, the level passes it in infinitely many rounds, almost surely. -/
theorem headroom_never_forever (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (p : ℝ≥0∞)
    (hp : p ≠ 0) (hpF : ∀ i, p ≤ μ (F i)) (X : ℕ → Ω → ℝ) (b x : ℝ) (hb : 0 < b) (h0 : ∀ t ω, 0 ≤ X t ω)
    (h1 : ∀ t ω, ω ∈ F t → X t ω + b ≤ X (t + 1) ω) : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  sorry

/-! ### 6. Headroom that grows -/

/-- **Headroom that grows like a logarithm is enough.** If for all large `t` an outage beginning in round `t` must last
at least `(1 + η) ln t / ln (1 / q)` rounds to cross, the chances of such outages have a finite sum. -/
theorem headroom_summable (q η : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hη : 0 < η) (n : ℕ → ℕ)
    (hn : ∀ᶠ t : ℕ in atTop, (1 + η) * Real.log t / Real.log (1 / q) ≤ n t) : Summable fun t => q ^ n t := by
  sorry

/-- **The logarithm is the exact order.** If for all large `t` an outage of at most `ln t / ln (1 / q)` rounds is enough
to cross, the chances of such outages have an infinite sum. -/
theorem headroom_not_summable (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ → ℕ)
    (hn : ∀ᶠ t : ℕ in atTop, (n t : ℝ) ≤ Real.log t / Real.log (1 / q)) : ¬ Summable fun t => q ^ n t := by
  sorry

/-- **What a finite sum buys.** Rounds fail independently with chance `q`, and an outage beginning in round `t` crosses
only if it lasts `n t` rounds. If `∑ q ^ n t` is finite, then almost surely only finitely many outages ever cross, and
for every `ε > 0` there is a round from which on the chance of ever crossing is at most `ε`. -/
theorem growing_headroom (F : ℕ → Set Ω) (hind : iIndepSet F μ) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : ∀ i, μ (F i) ≤ ENNReal.ofReal q) (n : ℕ → ℕ) (hs : Summable fun t => q ^ n t) :
    (∀ᵐ ω ∂μ, ∀ᶠ t in atTop, ∃ i < n t, ω ∉ F (t + i)) ∧
    ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ t0, μ {ω | ∃ t, t0 ≤ t ∧ ∀ i < n t, ω ∈ F (t + i)} ≤ ε := by
  sorry

/-- **Work that falls like one over the logarithm closes the gap.** The room above the level the gate holds is `H > 0`.
In a failed round `t` at most `c / ln t` enters. An outage beginning in round `t` that crosses lasts at least `n t`
rounds, where `n t · c / ln t ≥ H`. If `(1 + η) c ≤ H ln (1 / q)` for some `η > 0`, then `∑ q ^ n t` is finite, and
`growing_headroom` applies. -/
theorem log_decline_closes_gap (q η c H : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hη : 0 < η) (hc : 0 < c)
    (hcH : (1 + η) * c ≤ H * Real.log (1 / q)) (n : ℕ → ℕ)
    (hn : ∀ᶠ t : ℕ in atTop, H ≤ n t * (c / Real.log t)) : Summable fun t => q ^ n t := by
  sorry

/-- (helper) Independent rounds: events about disjoint blocks of rounds are independent. -/
theorem blocks_independent (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ)
    (J : ℕ → Finset ℕ) (hJ : ∀ j k, j ≠ k → Disjoint (J j) (J k)) : iIndepSet (fun k => ⋂ i ∈ J k, F i) μ := by
  sorry

/-- (helper) One step of `ln ln`: if `L m ≤ ln s`, then `L (ln ln (s + m) − ln ln s) ≤ 1 / s`. -/
theorem loglog_step (s m L : ℝ) (hs : 1 < s) (hm : 0 ≤ m) (hL : 0 < L) (h : m * L ≤ Real.log s) :
    L * (Real.log (Real.log (s + m)) - Real.log (Real.log s)) ≤ 1 / s := by
  sorry

/-- **Headroom that grows no faster than `ln t / ln (1 / q)` is not enough.** Rounds fail independently, each with
chance at least `q`. If for all large `t` an outage beginning in round `t` crosses once it lasts `n t ≥ 1` rounds, with
`n t ≤ ln t / ln (1 / q)`, then almost surely such outages come infinitely often. With `headroom_summable`, the exact
rate of headroom that closes the gap is `ln t / ln (1 / q)`. -/
theorem slow_headroom_fails (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hq : ∀ i, ENNReal.ofReal q ≤ μ (F i)) (n : ℕ → ℕ)
    (hn1 : ∀ᶠ t in atTop, 1 ≤ n t) (hn : ∀ᶠ t : ℕ in atTop, (n t : ℝ) ≤ Real.log t / Real.log (1 / q)) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, ∀ i < n t, ω ∈ F (t + i) := by
  sorry

/-- **The constant matters.** The room above the level the gate holds is `H`, and in a failed round `t` exactly
`c / ln t` enters. If `c > H ln (1 / q)`, then almost surely outages that use up the whole room come infinitely often,
though the work falls to zero. With `log_decline_closes_gap`, the dividing constant is `H ln (1 / q)`; equality itself
is not settled here. -/
theorem log_decline_too_large (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q c H : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hq : ∀ i, ENNReal.ofReal q ≤ μ (F i)) (hc : 0 < c)
    (hcH : H * Real.log (1 / q) < c) :
    ∀ᵐ ω ∂μ, ∃ᶠ t : ℕ in atTop, ∃ m : ℕ, (∀ i < m, ω ∈ F (t + i)) ∧
      H < ∑ i ∈ range m, c / Real.log ((t : ℝ) + i) := by
  sorry

end Veil.RecoveringII
