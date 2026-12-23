/-
veil: release 55, how long a gate can last, continued: the mean wait for a run of failures, a common cause, the paper's
example, and limits on what may be said (the text after Proposition 11.24). PROOFS, 22 December 2026.
The statements are those of statements/JoinedLawII_Statements.lean, word for word. Helper lemmas carry docstrings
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
  classical
  by_cases h : ∃ s, ∀ i < N, ω ∈ F (s + i)
  · have h1 : waitRun F N ω = ((Nat.find h + N : ℕ) : ℝ≥0∞) :=
      le_antisymm (iInf₂_le (Nat.find h) (Nat.find_spec h)) (le_iInf₂ fun s hs => by
        exact_mod_cast Nat.add_le_add_right (Nat.find_min' h hs) N)
    have h2 : ∀ m, ω ∈ (RunBy F N m)ᶜ ↔ m < Nat.find h + N := by
      intro m
      constructor
      · intro hm
        by_contra hlt
        exact hm ⟨Nat.find h, by omega, Nat.find_spec h⟩
      · rintro hm ⟨s, hs, hs'⟩
        exact Nat.find_min h (m := s) (by omega) hs'
    rw [h1, tsum_eq_sum (s := range (Nat.find h + N))]
    · rw [sum_congr rfl fun m hm => Set.indicator_of_mem ((h2 m).2 (mem_range.1 hm)) _]
      simp
    · intro m hm
      exact Set.indicator_of_notMem (fun h' => hm (mem_range.2 ((h2 m).1 h'))) _
  · have h1 : waitRun F N ω = ⊤ := by
      simp only [waitRun, iInf_eq_top]
      intro s hs
      exact absurd ⟨s, hs⟩ h
    have h2 : ∀ m, ω ∈ (RunBy F N m)ᶜ := fun m ⟨s, _, hs⟩ => h ⟨s, hs⟩
    rw [h1]
    simp [Set.indicator_of_mem (h2 _)]

/-- (helper) An exact conditional chance on `C`, on sets. -/
theorem cond_eq_set {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {B C : Set Ω} (hB : MeasurableSet B) {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ ω ∂μ, ω ∈ C → (μ⟦B | m⟧) ω = c) {A : Set Ω}
    (hA : MeasurableSet[m] A) (hAC : A ⊆ C) : μ (A ∩ B) = ENNReal.ofReal c * μ A := by
  refine le_antisymm (cond_le_set hm hB (h.mono fun ω h' hω => (h' hω).le) hA hAC) ?_
  have h1 := cond_ge_set hm hB (h.mono fun ω h' hω => (h' hω).ge) hA hAC
  rw [← ofReal_measureReal (μ := μ) (s := A), ← ofReal_measureReal (μ := μ) (s := A ∩ B), ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal h1

/-- (helper) After `m` rounds no run is complete, and the last round, if there was one, had the gate up. -/
def Fresh (F : ℕ → Set Ω) (N m : ℕ) : Set Ω := {ω | ω ∉ RunBy F N m ∧ ∀ s, s + 1 = m → ω ∉ F s}

/-- (helper) After `M` rounds no run is complete, and the last `k` rounds, and no more, had the gate down. -/
def Streak (F : ℕ → Set Ω) (N k M : ℕ) : Set Ω := {ω | ∃ m, m + k = M ∧ ω ∈ Fresh F N m ∧ ∀ i < k, ω ∈ F (m + i)}

omit mΩ in
/-- (helper) A streak of length `k` began `k` rounds ago. -/
theorem streak_shift (F : ℕ → Set Ω) (N k m : ℕ) :
    Streak F N k (m + k) = Fresh F N m ∩ {ω | ∀ i < k, ω ∈ F (m + i)} := by
  ext ω
  constructor
  · rintro ⟨m', h, h1⟩
    obtain rfl : m' = m := by omega
    exact h1
  · exact fun h => ⟨m, rfl, h⟩

omit mΩ in
/-- (helper) No streak is longer than the number of rounds so far. -/
theorem streak_empty (F : ℕ → Set Ω) (N : ℕ) {k M : ℕ} (h : M < k) : Streak F N k M = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro ω ⟨m, h1, -⟩
  omega

/-- (helper) That a new run may begin at round `m` is known before round `m`. -/
theorem measurableSet_fresh (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t))
    (N m : ℕ) : MeasurableSet[ℱ m] (Fresh F N m) := by
  have h : Fresh F N m = (RunBy F N m)ᶜ ∩ ⋂ s, ⋂ (_ : s + 1 = m), (F s)ᶜ := by
    ext ω; simp [Fresh]
  rw [h]
  exact (measurableSet_runBy ℱ F hF N m).compl.inter (MeasurableSet.iInter fun s => MeasurableSet.iInter fun hs =>
    (ℱ.mono hs.le _ (hF s)).compl)

/-- (helper) The length of the present streak is an event. -/
theorem measurableSet_streak (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t))
    (N k M : ℕ) : MeasurableSet (Streak F N k M) := by
  rcases Nat.lt_or_ge M k with h | h
  · rw [streak_empty F N h]; exact MeasurableSet.empty
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + k := ⟨M - k, by omega⟩
    rw [streak_shift]
    have h1 : {ω | ∀ i < k, ω ∈ F (m + i)} = ⋂ i, ⋂ (_ : i < k), F (m + i) := by ext ω; simp
    rw [h1]
    exact (ℱ.le _ _ (measurableSet_fresh ℱ F hF N m)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ℱ.le _ _ (hF _))

omit mΩ in
/-- (helper) While no run is complete, exactly one streak of fewer than `N` failures is under way. -/
theorem no_run_eq_streaks (F : ℕ → Set Ω) {N : ℕ} (M : ℕ) :
    (RunBy F N M)ᶜ = ⋃ k ∈ range N, Streak F N k M := by
  classical
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_iUnion, mem_range, exists_prop]
  constructor
  · intro h
    have hex : ∃ k, ∀ s, s + 1 + k = M → ω ∉ F s := ⟨M, fun s hs => by omega⟩
    have hk := Nat.find_spec hex
    have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
    have hkM : Nat.find hex ≤ M := Nat.find_min' hex fun s hs => by omega
    generalize Nat.find hex = k at hk hmin hkM
    have htail : ∀ i < k, ω ∈ F (M - k + i) := by
      intro i hi
      have := hmin (k - 1 - i) (by omega)
      push Not at this
      obtain ⟨s, hs, hs'⟩ := this
      rwa [show M - k + i = s by omega]
    have hkN : k < N := by
      by_contra hc
      refine h ⟨M - N, by omega, fun i hi => ?_⟩
      have := htail (k - N + i) (by omega)
      rwa [show M - k + (k - N + i) = M - N + i by omega] at this
    exact ⟨k, hkN, M - k, by omega, ⟨fun h' => h (runBy_mono F N (by omega) h'), fun s hs => hk s (by omega)⟩, htail⟩
  · rintro ⟨k, hk, m, hm, ⟨h1, h2⟩, h3⟩ ⟨s, hs, hs'⟩
    by_cases h4 : s + N ≤ m
    · exact h1 ⟨s, h4, hs'⟩
    · rcases Nat.eq_zero_or_pos m with h5 | h5
      · omega
      · refine h2 (m - 1) (by omega) ?_
        have := hs' (m - 1 - s) (by omega)
        rwa [show s + (m - 1 - s) = m - 1 by omega] at this

omit mΩ in
/-- (helper) Two different streaks are not under way at once. -/
theorem streak_disjoint (F : ℕ → Set Ω) (N M : ℕ) {j k : ℕ} (h : j < k) :
    Disjoint (Streak F N j M) (Streak F N k M) := by
  rw [Set.disjoint_left]
  rintro ω ⟨m, hm, ⟨-, h1⟩, -⟩ ⟨m', hm', -, h2⟩
  refine h1 (m - 1) (by omega) ?_
  have := h2 (m - 1 - m') (by omega)
  rwa [show m' + (m - 1 - m') = m - 1 by omega] at this

omit mΩ in
/-- (helper) If a run ever comes, the first one starts from a fresh state, at exactly one time. -/
theorem first_run_fresh (F : ℕ → Set Ω) {N : ℕ} (hN : 1 ≤ N) :
    {ω | ∃ s, ∀ i < N, ω ∈ F (s + i)} = ⋃ m, Fresh F N m ∩ {ω | ∀ i < N, ω ∈ F (m + i)} := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨Nat.find h, ⟨?_, fun s hs hsF => ?_⟩, Nat.find_spec h⟩
    · rintro ⟨s, hs, hs'⟩
      exact Nat.find_min h (m := s) (by omega) hs'
    · refine Nat.find_min h (m := s) (by omega) fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with h1 | h1
      · rwa [h1, add_zero]
      · have := Nat.find_spec h (i - 1) (by omega)
        rwa [show Nat.find h + (i - 1) = s + i by omega] at this
  · rintro ⟨m, -, h⟩
    exact ⟨m, h⟩

omit mΩ in
/-- (helper) The first run ends in one round only. -/
theorem first_run_disjoint (F : ℕ → Set Ω) (N : ℕ) :
    Pairwise (Function.onFun Disjoint fun m => Fresh F N m ∩ {ω | ∀ i < N, ω ∈ F (m + i)}) := by
  have key : ∀ a b : ℕ, a < b → Disjoint (Fresh F N a ∩ {ω | ∀ i < N, ω ∈ F (a + i)})
      (Fresh F N b ∩ {ω | ∀ i < N, ω ∈ F (b + i)}) := by
    intro a b hab
    rw [Set.disjoint_left]
    rintro ω ⟨-, h1⟩ ⟨⟨h2, h3⟩, -⟩
    by_cases h : a + N ≤ b
    · exact h2 ⟨a, h, h1⟩
    · refine h3 (b - 1) (by omega) ?_
      have := h1 (b - 1 - a) (by omega)
      rwa [show a + (b - 1 - a) = b - 1 by omega] at this
  intro a b hab
  rcases lt_or_gt_of_ne hab with h | h
  · exact key a b h
  · exact (key b a h).symm

/-- (helper) From a failed round, `k` more follow at once with chance exactly `r ^ k`. -/
theorem down_chance [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℝ}
    (hF : FailsExactly μ ℱ F (fun _ => p) fun _ => r) (hr : 0 ≤ r) : ∀ k s A, MeasurableSet[ℱ (s + 1)] A →
      A ⊆ F s → μ (A ∩ {ω | ∀ i < k, ω ∈ F (s + 1 + i)}) = ENNReal.ofReal r ^ k * μ A := by
  intro k
  induction k with
  | zero => intro s A _ _; simp
  | succ k ih =>
    intro s A hA hAF
    have h1 := cond_eq_set (ℱ.le (s + 1)) (ℱ.le _ _ (hF.known (s + 1))) hr (hF.down s) hA hAF
    have h2 : A ∩ {ω | ∀ i < k + 1, ω ∈ F (s + 1 + i)}
        = A ∩ F (s + 1) ∩ {ω | ∀ i < k, ω ∈ F (s + 1 + 1 + i)} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.forall_lt_succ_left, add_zero, and_assoc]
      refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun i _ => ?_
      rw [show s + 1 + 1 + i = s + 1 + (i + 1) by ring]
    rw [h2, ih (s + 1) _ ((ℱ.mono (Nat.le_succ _) _ hA).inter (hF.known (s + 1))) Set.inter_subset_right, h1]
    ring

/-- (helper) From a fresh state, `k + 1` failures follow at once with chance exactly `p r ^ k`. -/
theorem fresh_chance [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℝ}
    (hF : FailsExactly μ ℱ F (fun _ => p) fun _ => r) (hp : 0 ≤ p) (hr : 0 ≤ r) (N k m : ℕ) :
    μ (Fresh F N m ∩ {ω | ∀ i < k + 1, ω ∈ F (m + i)})
      = ENNReal.ofReal p * ENNReal.ofReal r ^ k * μ (Fresh F N m) := by
  have hA := measurableSet_fresh ℱ F hF.known N m
  have h1 : μ (Fresh F N m ∩ F m) = ENNReal.ofReal p * μ (Fresh F N m) := by
    rcases m with _ | s
    · exact cond_eq_set (C := Set.univ) (ℱ.le 0) (ℱ.le _ _ (hF.known 0)) hp (hF.first.mono fun ω h _ => h) hA
        (Set.subset_univ _)
    · exact cond_eq_set (C := (F s)ᶜ) (ℱ.le (s + 1)) (ℱ.le _ _ (hF.known (s + 1))) hp (hF.up s) hA
        fun ω hω => hω.2 s rfl
  have h2 : Fresh F N m ∩ {ω | ∀ i < k + 1, ω ∈ F (m + i)}
      = Fresh F N m ∩ F m ∩ {ω | ∀ i < k, ω ∈ F (m + 1 + i)} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.forall_lt_succ_left, add_zero, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun i _ => ?_
    rw [show m + 1 + i = m + (i + 1) by ring]
  rw [h2, down_chance hF hr k m _ ((ℱ.mono (Nat.le_succ _) _ hA).inter (hF.known m)) Set.inter_subset_right, h1]
  ring

/-- **The mean wait for a run of failures.** Given every past, the gate goes down with chance `p > 0` after a round in
which it was up, and in the first round, and with chance `r > 0` after a round in which it was down. The mean number of
rounds up to and including the end of the first `n + 1` failures in a row is
`(1 / p + (1 + r + ⋯ + r ^ (n - 1))) / r ^ n`. Here `r = 1` is allowed. -/
theorem mean_wait [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℝ}
    (hF : FailsExactly μ ℱ F (fun _ => p) fun _ => r) (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (n : ℕ) :
    ∫⁻ ω, waitRun F (n + 1) ω ∂μ = ENNReal.ofReal ((1 / p + ∑ i ∈ range n, r ^ i) / r ^ n) := by
  set N := n + 1 with hN
  set P := ENNReal.ofReal p with hP
  set R := ENNReal.ofReal r with hR
  set a := ∑' m, μ (Fresh F N m) with ha
  have hRm : ∀ m, MeasurableSet ((RunBy F N m)ᶜ) := fun m => (ℱ.le _ _ (measurableSet_runBy ℱ F hF.known N m)).compl
  -- the first run comes for certain, and from a fresh state
  have h1 : a * (P * R ^ n) = 1 := by
    have h2 := run_certain hF.atLeast antitone_const antitone_const (fun _ => ⟨hp.le, hp1⟩) (fun _ => ⟨hr.le, hr1⟩)
      (N := N) (by omega) (by rw [summable_const_iff]; positivity)
    have h3 : MeasurableSet {ω | ∃ s, ∀ i < N, ω ∈ F (s + i)} := by
      have : {ω | ∃ s, ∀ i < N, ω ∈ F (s + i)} = ⋃ s, ⋂ i, ⋂ (_ : i < N), F (s + i) := by ext ω; simp
      rw [this]
      exact MeasurableSet.iUnion fun s => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        ℱ.le _ _ (hF.known _)
    have h4 : μ {ω | ∃ s, ∀ i < N, ω ∈ F (s + i)} = 1 := (mem_ae_iff_prob_eq_one h3).1 h2
    rw [first_run_fresh F (by omega), measure_iUnion (first_run_disjoint F N) fun m => by
      rw [← streak_shift]; exact measurableSet_streak ℱ F hF.known N _ _] at h4
    simp_rw [hN, fresh_chance hF hp.le hr.le] at h4
    rw [ENNReal.tsum_mul_left, mul_comm] at h4
    exact h4
  -- the wait is the time spent in the streaks shorter than a run
  have h5 : ∫⁻ ω, waitRun F N ω ∂μ = ∑ k ∈ range N, ∑' m, μ (Streak F N k (m + k)) := by
    simp_rw [waitRun_eq_tsum]
    rw [lintegral_tsum fun m => (measurable_const.indicator (hRm m)).aemeasurable]
    have h6 : ∀ M, ∫⁻ ω, ((RunBy F N M)ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ
        = ∑ k ∈ range N, μ (Streak F N k M) := by
      intro M
      rw [lintegral_indicator (hRm M), setLIntegral_const, one_mul, no_run_eq_streaks, measure_biUnion_finset]
      · intro j _ k _ hjk
        rcases lt_or_gt_of_ne hjk with h | h
        · exact streak_disjoint F N M h
        · exact (streak_disjoint F N M h).symm
      · exact fun k _ => measurableSet_streak ℱ F hF.known N k M
    simp_rw [h6]
    rw [Summable.tsum_finsetSum fun j _ => CompleteLattice.summable]
    refine sum_congr rfl fun k _ => ?_
    rw [← Summable.sum_add_tsum_nat_add' (k := k) CompleteLattice.summable, sum_eq_zero, zero_add]
    intro M hM
    rw [streak_empty F N (mem_range.1 hM), measure_empty]
  have h7 : ∫⁻ ω, waitRun F N ω ∂μ = (1 + P * ∑ i ∈ range n, R ^ i) * a := by
    rw [h5, hN, sum_range_succ']
    simp_rw [streak_shift, fresh_chance hF hp.le hr.le]
    simp only [ENNReal.tsum_mul_left, Nat.not_lt_zero, false_imp_iff, implies_true, Set.ofPred_true, Set.inter_univ]
    rw [← sum_mul, ← mul_sum, add_mul, one_mul, add_comm]
  have h8 : a = (P * R ^ n)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left h1
  have h9 : P * R ^ n = ENNReal.ofReal (p * r ^ n) := by
    rw [hP, hR, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hp.le]
  have h10 : 1 + P * ∑ i ∈ range n, R ^ i = ENNReal.ofReal (1 + p * ∑ i ∈ range n, r ^ i) := by
    have h11 : (0 : ℝ) ≤ ∑ i ∈ range n, r ^ i := sum_nonneg fun i _ => by positivity
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul hp.le,
      ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    simp_rw [ENNReal.ofReal_pow hr.le]
    rfl
  rw [h7, h8, h9, h10, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- **The mean wait, in closed form.** For `0 < p ≤ 1` and `0 < r < 1`, the first run of `N ≥ 1` failures ends after
`(1 / p + (1 - r ^ (N - 1)) / (1 - r)) / r ^ (N - 1)` rounds on average. -/
theorem mean_wait_real [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℝ}
    (hF : FailsExactly μ ℱ F (fun _ => p) fun _ => r) (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hr1 : r < 1) {N : ℕ}
    (hN : 1 ≤ N) :
    ∫⁻ ω, waitRun F N ω ∂μ = ENNReal.ofReal ((1 / p + (1 - r ^ (N - 1)) / (1 - r)) / r ^ (N - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have h1 : (1 - r ^ n) / (1 - r) = ∑ i ∈ range n, r ^ i := by
    rw [div_eq_iff (by linarith), geom_sum_mul_neg]
  rw [mean_wait hF hp hp1 hr hr1.le n, Nat.add_sub_cancel, h1]

/-- When a failure is no likelier after a failure, this is the formula for independent rounds. -/
theorem wait_same {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (1 / q + (1 - q ^ n) / (1 - q)) / q ^ n = (1 - q ^ (n + 1)) / (q ^ (n + 1) * (1 - q)) := by
  have h1 : 1 - q ≠ 0 := by linarith
  field_simp
  ring

/-- The figures in the text: at `p = 1/100` and `N = 11`, exactly `104,446` rounds if a failure is as likely as not to
last another round, and between `1.01 × 10 ^ 22` and `1.02 × 10 ^ 22` if failures are independent. -/
theorem wait_figures :
    (1 / (1 / 100) + (1 - (1 / 2) ^ 10) / (1 - 1 / 2)) / (1 / 2) ^ 10 = (104446 : ℝ) ∧
    (1.01e22 : ℝ) < (1 / (1 / 100) + (1 - (1 / 100) ^ 10) / (1 - 1 / 100)) / (1 / 100) ^ 10 ∧
    (1 / (1 / 100) + (1 - (1 / 100) ^ 10) / (1 - 1 / 100)) / (1 / 100) ^ 10 < (1.02e22 : ℝ) := by
  norm_num

/-! ### 2. A common cause -/

/-- **A cause that lasts is charged like harm at once.** If the chance `R t` of another failure stays between `c` and
`1`, the sum of Proposition 11.24(c) lies between `c ^ (N - 1) ∑ p t` and `∑ p t`. The sums may be infinite. -/
theorem common_cause (p R : ℕ → ℝ) (c : ℝ) (hp : ∀ t, 0 ≤ p t) (hc : 0 ≤ c) (hcR : ∀ t, c ≤ R t) (hR : ∀ t, R t ≤ 1)
    (N : ℕ) : ENNReal.ofReal (c ^ (N - 1)) * ∑' t, ENNReal.ofReal (p t) ≤ ∑' t, ENNReal.ofReal (p t * R t ^ (N - 1)) ∧
      ∑' t, ENNReal.ofReal (p t * R t ^ (N - 1)) ≤ ∑' t, ENNReal.ofReal (p t) := by
  constructor
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun t => ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hc _), mul_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc (hcR t) _) (hp t))
  · refine tsum_le_tsum fun t => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_right (hp t) (pow_le_one₀ (hc.trans (hcR t)) (hR t))

/-- **So for every `c > 0` its sum is finite exactly when `∑ p t` is**, whatever `N` is. -/
theorem common_cause_iff (p R : ℕ → ℝ) (c : ℝ) (hp : ∀ t, 0 ≤ p t) (hc : 0 < c) (hcR : ∀ t, c ≤ R t)
    (hR : ∀ t, R t ≤ 1) (N : ℕ) : (Summable fun t => p t * R t ^ (N - 1)) ↔ Summable p := by
  have hcN : 0 < c ^ (N - 1) := pow_pos hc _
  constructor
  · intro h
    refine (summable_mul_left_iff hcN.ne').1
      (Summable.of_nonneg_of_le (fun t => mul_nonneg hcN.le (hp t)) (fun t => ?_) h)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (hcR t) _) (hp t)
  · intro h
    refine Summable.of_nonneg_of_le (fun t => mul_nonneg (hp t) (pow_nonneg (hc.le.trans (hcR t)) _)) (fun t => ?_) h
    exact mul_le_of_le_one_right (hp t) (pow_le_one₀ (hc.le.trans (hcR t)) (hR t))

/-! ### 3. The example in the text -/

/-- **The example with `x₀ = b = x / 2` and recovery of a tenth.** The harm needs two failures, and `G = 42` is a clear
time. The window behind it is `K = 43`, the least one that the condition allows. -/
theorem half_threshold {x : ℝ} (hx : 0 < x) :
    Needs (1 / 10) (x / 2) (x / 2) x 2 ∧ ClearTime (1 / 10) (x / 2) (x / 2) x 2 (42 : ℕ) ∧
      x - x / 2 < (x / 2 - 1 / 10 * (x / 2)) * (wSum (1 - 1 / 10) (2 - 1) + (1 - 1 / 10) ^ 42 / (1 / 10)) := by
  have hw1 : wSum (1 - 1 / 10) 1 = 1 := by simp [wSum]
  have hw2 : wSum (1 - 1 / 10) 2 = 19 / 10 := by norm_num [wSum, sum_range_succ]
  refine ⟨⟨?_, fun k hk => ?_⟩, Or.inr ⟨by norm_num, 43, by norm_num, rfl, ?_⟩, ?_⟩
  · change x - x / 2 < (x / 2 - 1 / 10 * (x / 2)) * wSum (1 - 1 / 10) 2
    rw [hw2]; linarith
  · by_contra hc
    have h1 : wSum (1 - 1 / 10) k ≤ 1 :=
      (w_mono (show (0 : ℝ) ≤ 1 - 1 / 10 by norm_num) (show k ≤ 1 by omega)).trans hw1.le
    have h2 : x - x / 2 < (x / 2 - 1 / 10 * (x / 2)) * wSum (1 - 1 / 10) k := hk
    nlinarith
  · rw [show 2 - 1 = 1 from rfl, hw1]
    have h : (1 : ℝ) + (1 - 1 / 10) ^ 43 / (1 / 10) ≤ 10 / 9 := by norm_num
    nlinarith
  · rw [show 2 - 1 = 1 from rfl, hw1]
    have h : (10 : ℝ) / 9 < 1 + (1 - 1 / 10) ^ 42 / (1 / 10) := by norm_num
    nlinarith

/-! ### 4. Limits on what may be said -/

/-- **Headroom can decide what lasts.** One gate, which fails in round `t` with chance `1 / (t + 3)`, whatever came
before. The stock recovers two thirds a round, starts at `3`, and takes in `8` in a failed round. The level passes `8`,
almost surely. It ever passes `10` with chance at most `1/2`. Neither threshold is passive. -/
theorem headroom_decides (p : ℕ → ℝ) (hpdef : p = fun t : ℕ => 1 / ((t : ℝ) + 3)) :
    FailsExactly draws before (gate p p) p p ∧
      (∀ᵐ ω ∂draws, ∃ t, 8 < lev (2 / 3) 3 8 (downs (gate p p) ω) t) ∧
      draws {ω | ∃ t, 10 < lev (2 / 3) 3 8 (downs (gate p p) ω) t} ≤ ENNReal.ofReal (1 / 2) := by
  have hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t
    rw [hpdef]
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hpa : Antitone p := by
    intro s t h
    rw [hpdef]
    have h1 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have h2 : (s : ℝ) ≤ t := by exact_mod_cast h
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hF := gate_exact p p hp hp
  have hFm : ∀ t, MeasurableSet (gate p p t) := fun t => before.le _ _ (hF.known t)
  have hc : ∀ t, ∀ᵐ ω ∂draws, (draws⟦gate p p t | before t⟧) ω = p t := by
    intro t
    rcases t with _ | t
    · exact hF.first
    · filter_upwards [hF.up t, hF.down t] with ω h1 h2
      by_cases h : ω ∈ gate p p t
      · exact h2 h
      · exact h1 h
  refine ⟨hF, ?_, ?_⟩
  · refine harm_certain (N := 1) hF.atLeast hpa hpa hp hp (by norm_num) (by norm_num) (by norm_num)
      ⟨by norm_num [wSum], fun k hk => ?_⟩ ?_ (fun t ω => lev (2 / 3) 3 8 (downs (gate p p) ω) t)
      (Eventually.of_forall fun ω => lev_worst _ _ _ _)
    · by_contra hc
      obtain rfl : k = 0 := by omega
      norm_num [wSum] at hk
    · intro h
      simp only [Nat.sub_self, pow_zero, mul_one] at h
      have h1 : Summable fun t : ℕ => 1 / (((t + 3 : ℕ)) : ℝ) := by
        refine h.congr fun t => ?_
        rw [hpdef]; push_cast; rfl
      exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 3).1 h1)
  · have h1 := gate_bound (μ := draws) before (gate p p) hF.known ((1 : ℕ) : ℕ∞) p p (fun t => ?_) (fun t s hts => ?_)
      (by norm_num) (by norm_num) (by norm_num) example_stock.2
      (fun t ω => lev (2 / 3) 3 8 (downs (gate p p) ω) t)
      (Eventually.of_forall fun ω => lev_stock (by norm_num) (by norm_num) (by norm_num) _)
    · refine h1.trans (ENNReal.tsum_le_of_sum_range_le fun n => ?_)
      have h2 : ∀ n : ℕ, ∑ t ∈ range n, p t * p t ^ (2 - 1) ≤ 1 / 2 - 1 / ((n : ℝ) + 2) := by
        intro n
        induction n with
        | zero => norm_num
        | succ n ih =>
          rw [sum_range_succ]
          have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          have h4 : p n * p n ^ (2 - 1) ≤ 1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := by
            rw [hpdef]
            simp only [show 2 - 1 = 1 from rfl, pow_one]
            rw [div_mul_div_comm, div_sub_div _ _ (by positivity) (by positivity),
              div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          push_cast
          rw [show (n : ℝ) + 1 + 2 = n + 3 by ring]
          linarith
      rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (hp t).1 (pow_nonneg (hp t).1 _)]
      refine ENNReal.ofReal_le_ofReal ((h2 n).trans ?_)
      have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
      linarith
    · have hBm : MeasurableSet (BeginsAt (gate p p) ((1 : ℕ) : ℕ∞) t) :=
        before.le _ _ (measurableSet_beginsAt before (gate p p) hF.known _ t)
      have h2 : draws⟦BeginsAt (gate p p) ((1 : ℕ) : ℕ∞) t | before t⟧ ≤ᵐ[draws] draws⟦gate p p t | before t⟧ := by
        refine condExp_mono ((integrable_const (1 : ℝ)).indicator hBm) ((integrable_const (1 : ℝ)).indicator (hFm t)) ?_
        exact Eventually.of_forall fun ω => Set.indicator_le_indicator_of_subset
          (show BeginsAt (gate p p) ((1 : ℕ) : ℕ∞) t ⊆ gate p p t from fun _ h => h.1) (fun _ => zero_le_one) ω
      filter_upwards [h2, hc t] with ω h3 h4 using h3.trans h4.le
    · have h2 : Again (gate p p) ((1 : ℕ) : ℕ∞) s = gate p p (s + 1) := by
        ext ω
        constructor
        · rintro ⟨j, ⟨h3, h4⟩, h5⟩
          have h6 : j - s ≤ 1 := by exact_mod_cast h4
          rwa [show s + 1 = j by omega]
        · exact fun h => ⟨s + 1, ⟨Nat.lt_succ_self s, by simp⟩, h⟩
      rw [h2]
      exact (hc (s + 1)).mono fun ω h3 _ => h3.le.trans (hpa (by omega))

/-- **If recovery goes on in failed rounds, falling work settles, whatever its constant.** Let every round, failed ones
included, recover at least the share `ϱ > 0`. Let a round with the gate up add at most `ϱ x₀`, with `0 < x₀ < x`, and a
failed round `t` at most `c / ln t`. Then from some round on the level never passes `x`, for every `c` and every set of
failed rounds. So "again and again" for a large `c` needs failed rounds without recovery. -/
theorem falling_dose_settles {ϱ x₀ x c : ℝ} (h0 : 0 < ϱ) (h1 : ϱ ≤ 1) (hx0 : 0 < x₀) (hx : x₀ < x) (D : Set ℕ)
    (X y : ℕ → ℝ) (hX : ∀ t, X (t + 1) ≤ (1 - ϱ) * X t + y t) (hup : ∀ t ∉ D, y t ≤ ϱ * x₀)
    (hdown : ∀ t ∈ D, y t ≤ c / Real.log t) : ∀ᶠ t in atTop, X t ≤ x := by
  have h2 : Tendsto (fun t : ℕ => c / Real.log (t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (h2.eventually_le_const (mul_pos h0 hx0))
  have h3 : ∀ t ≥ T, y t ≤ ϱ * x₀ := by
    intro t ht
    by_cases h : t ∈ D
    · exact (hdown t h).trans (hT t ht)
    · exact hup t h
  have h4 : ∀ k, X (T + k) - x₀ ≤ (1 - ϱ) ^ k * (X T - x₀) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h5 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 h1)
      have h6 := hX (T + k)
      have h7 := h3 (T + k) (by omega)
      rw [pow_succ', ← add_assoc]
      linarith
  have h5 : Tendsto (fun k : ℕ => (1 - ϱ) ^ k * (X T - x₀)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 h1) (by linarith)).mul_const (X T - x₀)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h5.eventually_le_const (sub_pos.2 hx))
  refine eventually_atTop.2 ⟨T + K, fun t ht => ?_⟩
  have h6 := h4 (t - T)
  have h7 := hK (t - T) (by omega)
  rw [show T + (t - T) = t by omega] at h6
  linarith

/-- **No bound from a record on how long a failure lasts.** `last w` is the quantity to be bounded in the world `w`, in
any order with a greatest element: for example the greatest number of rounds that a real failure can last, with `⊤` for
"without end". If each world of the class has another with the same law of the record and `last = ⊤`, then a bound that
is wrong with chance at most `δ` in every world is finite with chance at most `δ` in every world. -/
theorem no_finite_bound_from_record {W 𝓡 α : Type*} [MeasurableSpace 𝓡] [Preorder α] [OrderTop α] (P : W → Measure 𝓡)
    (last : W → α) (hw : ∀ w, ∃ w', P w' = P w ∧ last w' = ⊤) (L : 𝓡 → α) (δ : ℝ≥0∞)
    (hL : ∀ w, P w {y | L y < last w} ≤ δ) (w : W) : P w {y | L y < ⊤} ≤ δ := by
  obtain ⟨w', h1, h2⟩ := hw w
  have := hL w'
  rwa [h1, h2] at this

end Veil.JoinedLawII
