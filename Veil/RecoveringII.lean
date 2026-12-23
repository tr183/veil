/-
veil: release 55, harm that recovers: what no sample shows, recovery built by an enforced term, and how long a gate
that sometimes fails lasts (Propositions 11.22 and 11.23, and the text after 11.24). PROOFS, 22 December 2026.
The statements are those of statements/RecoveringII_Statements.lean, word for word. Helper lemmas carry docstrings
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
  exact fun _ _ h _ hω s hs => hω s (hs.trans h)

omit mΩ in
/-- (helper) No run of `n` is complete before `n` rounds have passed. -/
theorem noRun_of_lt (F : ℕ → Set Ω) {n m : ℕ} (h : m < n) : noRun F n m = Set.univ := by
  refine Set.eq_univ_of_forall fun ω s hs => ?_
  omega

omit mΩ in
/-- (helper) The first `m` rounds decide whether a run was complete within them. -/
theorem noRun_past (F : ℕ → Set Ω) (n m k : ℕ) (hmk : m ≤ k) :
    MeasurableSet[MeasurableSpace.generateFrom {t | ∃ i ∈ Set.Iio k, F i = t}] (noRun F n m) := by
  have h1 : noRun F n m = ⋂ s, ⋂ (_ : s + n ≤ m), ⋃ i, ⋃ (_ : i < n), (F (s + i))ᶜ := by
    ext ω; simp [noRun]
  rw [h1]
  refine @MeasurableSet.iInter _ _ (_) _ _ fun s => ?_
  refine @MeasurableSet.iInter _ _ (_) _ _ fun hs => ?_
  refine @MeasurableSet.iUnion _ _ (_) _ _ fun i => ?_
  refine @MeasurableSet.iUnion _ _ (_) _ _ fun hi => ?_
  refine @MeasurableSet.compl _ _ (_) ?_
  exact MeasurableSpace.measurableSet_generateFrom ⟨s + i, by simp only [Set.mem_Iio]; omega, rfl⟩

/-- (helper) What the rounds before `k` decide is measurable. -/
theorem past_le (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (k : ℕ) :
    MeasurableSpace.generateFrom {t | ∃ i ∈ Set.Iio k, F i = t} ≤ mΩ := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro t ⟨i, _, rfl⟩
  exact hF i

/-- (helper) The event of having had no run is measurable. -/
theorem measurableSet_noRun (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (n m : ℕ) :
    MeasurableSet (noRun F n m) := by
  exact past_le F hF m _ (noRun_past F n m m le_rfl)

/-- (helper) An event decided by the rounds before `k` is independent of what happens in later rounds. -/
theorem past_inter_future (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (k : ℕ)
    (A : Set Ω) (hA : MeasurableSet[MeasurableSpace.generateFrom {t | ∃ i ∈ Set.Iio k, F i = t}] A)
    (J : Finset ℕ) (hJ : ∀ i ∈ J, k ≤ i) : μ (A ∩ ⋂ i ∈ J, F i) = μ A * ∏ i ∈ J, μ (F i) := by
  have hdis : Disjoint (Set.Iio k) (J : Set ℕ) := by
    rw [Set.disjoint_left]
    intro i hi hi'
    exact absurd (hJ i (by simpa using hi')) (not_le.2 hi)
  have h1 := hind.indep_generateFrom_of_disjoint hF _ _ hdis
  have h2 : MeasurableSet[MeasurableSpace.generateFrom {t | ∃ i ∈ (J : Set ℕ), F i = t}] (⋂ i ∈ J, F i) :=
    @Finset.measurableSet_biInter _ _ (_) _ J fun i hi =>
      MeasurableSpace.measurableSet_generateFrom ⟨i, by simpa using hi, rfl⟩
  rw [(Indep_iff _ _ μ).1 h1 _ _ hA h2, hind.meas_biInter]

omit mΩ in
/-- (helper) **The renewal step on paths.** There was no run within the first `m` rounds and the next `n` rounds are
all in `F`, exactly when for some `j < n` the first run is complete after exactly `m + j + 1` rounds and the rest of
those `n` rounds are in `F` too. -/
theorem noRun_inter_run (F : ℕ → Set Ω) (n m : ℕ) :
    noRun F n m ∩ ⋂ i ∈ Finset.Ico m (m + n), F i
      = ⋃ j ∈ range n, ((noRun F n (m + j) \ noRun F n (m + j + 1)) ∩
          ⋂ i ∈ Finset.Ico (m + j + 1) (m + n), F i) := by
  classical
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Ico, Set.mem_iUnion, mem_range, exists_prop,
    Set.mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        obtain ⟨i, hi, _⟩ := h1 0 (by omega)
        omega
      · exact h
    have h3 : ω ∉ noRun F n (m + (n - 1) + 1) := by
      intro h
      obtain ⟨i, hi, hi'⟩ := h m (by omega)
      exact hi' (h2 (m + i) ⟨by omega, by omega⟩)
    have hex : ∃ j, ω ∉ noRun F n (m + j + 1) := ⟨n - 1, h3⟩
    have hj : Nat.find hex ≤ n - 1 := Nat.find_min' hex h3
    refine ⟨Nat.find hex, by omega, ⟨?_, Nat.find_spec hex⟩, fun i hi => h2 i ⟨by omega, hi.2⟩⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; exact h1
    · have h4 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [not_not] at h4
      have : m + (Nat.find hex - 1) + 1 = m + Nat.find hex := by omega
      rwa [this] at h4
  · rintro ⟨j, hj, ⟨h1, h2⟩, h3⟩
    refine ⟨noRun_antitone F n (Nat.le_add_right m j) h1, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (m + j + 1) with h | h
    · simp only [noRun, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_not] at h2
      obtain ⟨s, hs, hs'⟩ := h2
      have hs2 : s + n = m + j + 1 := by
        by_contra hne
        obtain ⟨i', hi', hi''⟩ := h1 s (by omega)
        exact hi'' (hs' i' hi')
      have := hs' (i - s) (by omega)
      rwa [show s + (i - s) = i by omega] at this
    · exact h3 i ⟨h, hi.2⟩

/-- **The renewal equation.** With independent rounds, each in `F` with chance `q`: the chance of no run within `m`
rounds, times `q ^ n`, is the sum over `j < n` of the chance that the first run is complete after exactly
`m + j + 1` rounds, times `q ^ (n − 1 − j)`. -/
theorem renewal (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ≥0∞)
    (hq : ∀ i, μ (F i) = q) (n m : ℕ) :
    μ (noRun F n m) * q ^ n
      = ∑ j ∈ range n, μ (noRun F n (m + j) \ noRun F n (m + j + 1)) * q ^ (n - 1 - j) := by
  have h1 : μ (noRun F n m ∩ ⋂ i ∈ Finset.Ico m (m + n), F i) = μ (noRun F n m) * q ^ n := by
    rw [past_inter_future F hF hind m _ (noRun_past F n m m le_rfl) _
      fun i hi => (Finset.mem_Ico.1 hi).1]
    simp [hq]
  rw [← h1, noRun_inter_run, measure_biUnion_finset]
  · refine sum_congr rfl fun j hj => ?_
    rw [past_inter_future F hF hind (m + j + 1) _ _ _ fun i hi => (Finset.mem_Ico.1 hi).1]
    · simp only [hq, prod_const, Nat.card_Ico]
      congr 2; omega
    · exact @MeasurableSet.diff _ (_) _ _ (noRun_past F n _ _ (by omega)) (noRun_past F n _ _ le_rfl)
  · intro j _ k _ hjk
    have key : ∀ a b : ℕ, a < b → Disjoint
        ((noRun F n (m + a) \ noRun F n (m + a + 1)) ∩ ⋂ i ∈ Finset.Ico (m + a + 1) (m + n), F i)
        ((noRun F n (m + b) \ noRun F n (m + b + 1)) ∩ ⋂ i ∈ Finset.Ico (m + b + 1) (m + n), F i) := by
      intro a b hab
      rw [Set.disjoint_left]
      rintro ω ⟨⟨_, h2⟩, _⟩ ⟨⟨h3, _⟩, _⟩
      exact h2 (noRun_antitone F n (by omega) h3)
    rcases lt_or_gt_of_ne hjk with h | h
    · exact key j k h
    · exact (key k j h).symm
  · intro j _
    exact ((measurableSet_noRun F hF n _).diff (measurableSet_noRun F hF n _)).inter
      (Finset.measurableSet_biInter _ fun i _ => hF i)

omit mΩ in
/-- (helper) The wait is the number of `m` such that no run is complete within the first `m` rounds. -/
theorem waitRun_eq_tsum (F : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    waitRun F n ω = ∑' m, (noRun F n m).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  classical
  by_cases h : ∃ s, ∀ i < n, ω ∈ F (s + i)
  · have h1 : waitRun F n ω = ((Nat.find h + n : ℕ) : ℝ≥0∞) :=
      le_antisymm (iInf₂_le (Nat.find h) (Nat.find_spec h)) (le_iInf₂ fun s hs => by
        exact_mod_cast Nat.add_le_add_right (Nat.find_min' h hs) n)
    have h2 : ∀ m, ω ∈ noRun F n m ↔ m < Nat.find h + n := by
      intro m
      constructor
      · intro hm
        by_contra hlt
        obtain ⟨i, hi, hi'⟩ := hm (Nat.find h) (by omega)
        exact hi' (Nat.find_spec h i hi)
      · intro hm s hs
        have := Nat.find_min h (m := s) (by omega)
        push Not at this
        exact this
    rw [h1, tsum_eq_sum (s := range (Nat.find h + n))]
    · rw [sum_congr rfl fun m hm => Set.indicator_of_mem ((h2 m).2 (mem_range.1 hm)) _]
      simp
    · intro m hm
      exact Set.indicator_of_notMem (fun h' => hm (mem_range.2 ((h2 m).1 h'))) _
  · have h1 : waitRun F n ω = ⊤ := by
      simp only [waitRun, iInf_eq_top]
      intro s hs
      exact absurd ⟨s, hs⟩ h
    have h2 : ∀ m, ω ∈ noRun F n m := by
      intro m s _
      by_contra hc
      push Not at hc
      exact h ⟨s, hc⟩
    rw [h1]
    simp [Set.indicator_of_mem (h2 _)]

/-- (helper) The wait is measurable. -/
theorem measurable_waitRun (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (n : ℕ) :
    Measurable (waitRun F n) := by
  have : waitRun F n = fun ω => ∑' m, (noRun F n m).indicator (fun _ => (1 : ℝ≥0∞)) ω :=
    funext (waitRun_eq_tsum F n)
  rw [this]
  simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun m _ =>
    measurable_const.indicator (measurableSet_noRun F hF n m)

/-- (helper) The mean wait is the sum over `m` of the chance of no run within `m` rounds. -/
theorem lintegral_waitRun (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (n : ℕ) :
    ∫⁻ ω, waitRun F n ω ∂μ = ∑' m, μ (noRun F n m) := by
  simp_rw [waitRun_eq_tsum]
  rw [lintegral_tsum fun m => (measurable_const.indicator (measurableSet_noRun F hF n m)).aemeasurable]
  exact tsum_congr fun m => by rw [lintegral_indicator (measurableSet_noRun F hF n m)]; simp

/-- **A run comes, and comes back.** Independent rounds, each in `F` with chance at least `p > 0`: almost surely, for
infinitely many `s`, rounds `s, …, s + n − 1` are all in `F`, however large `n` is. -/
theorem runs_recur (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (p : ℝ≥0∞)
    (hp : p ≠ 0) (hpF : ∀ i, p ≤ μ (F i)) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∃ᶠ s in atTop, ∀ i < n, ω ∈ F (s + i) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ae_of_all _ fun ω => Frequently.of_forall fun s i hi => absurd hi (Nat.not_lt_zero i)
  set E : ℕ → Set Ω := fun j => ⋂ i ∈ (range n).image (fun i => j * n + i), F i with hE
  have hEm : ∀ j, MeasurableSet (E j) := fun j => Finset.measurableSet_biInter _ fun i _ => hF i
  have hEμ : ∀ j, μ (E j) = ∏ i ∈ (range n).image (fun i => j * n + i), μ (F i) := fun j =>
    hind.meas_biInter _
  have hdisj : ∀ j k : ℕ, j ≠ k → Disjoint ((range n).image (fun i => j * n + i))
      ((range n).image (fun i => k * n + i)) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [mem_image, mem_range] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨i', hi', h⟩ := hb
    apply hjk
    have h1 : (j * n + i) / n = j := by
      rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hi, add_zero]
    have h2 : (k * n + i') / n = k := by
      rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hi', add_zero]
    rw [← h1, ← h2, h]
  have hEind : iIndepSet E μ := by
    rw [iIndepSet_iff_meas_biInter hEm]
    intro J
    have h1 : ⋂ j ∈ J, E j = ⋂ i ∈ J.biUnion (fun j => (range n).image (fun i => j * n + i)), F i := by
      rw [Finset.set_biInter_biUnion]
    rw [h1, hind.meas_biInter, Finset.prod_biUnion fun j _ k _ hjk => hdisj j k hjk]
    exact prod_congr rfl fun j _ => (hEμ j).symm
  have hlow : ∀ j, p ^ n ≤ μ (E j) := by
    intro j
    rw [hEμ j, prod_image (by intro a _ b _ h; simpa using h)]
    calc p ^ n = ∏ _i ∈ range n, p := by simp
      _ ≤ ∏ i ∈ range n, μ (F (j * n + i)) := prod_le_prod fun i _ => hpF _
  have hsum : ∑' j, μ (E j) = ∞ := by
    refine top_unique ?_
    calc (∞ : ℝ≥0∞) = ∑' _j : ℕ, p ^ n := (ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero n hp)).symm
      _ ≤ ∑' j, μ (E j) := tsum_le_tsum hlow
  have h2 : ∀ᵐ ω ∂μ, ω ∈ limsup E atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hEm)).2
      (measure_limsup_eq_one hEm hEind hsum)
  filter_upwards [h2] with ω hω
  rw [mem_limsup_iff_frequently_mem] at hω
  have htend : Tendsto (fun j => j * n) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right j hn) tendsto_id
  refine htend.frequently (hω.mono fun j hj i hi => ?_)
  simp only [hE, Set.mem_iInter] at hj
  exact hj _ (mem_image.2 ⟨i, mem_range.2 hi, rfl⟩)

/-- (helper) The chances that the first run is complete after exactly `j + 1`, `j + 2`, … rounds sum to one, for
`j < n`: a run is certain, and none is complete before round `n`. -/
theorem tsum_first_run (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ≥0∞)
    (hq0 : q ≠ 0) (hq : ∀ i, μ (F i) = q) (n j : ℕ) (hj : j < n) :
    ∑' m, μ (noRun F n (m + j) \ noRun F n (m + j + 1)) = 1 := by
  classical
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  rw [← measure_iUnion]
  · rw [← mem_ae_iff_prob_eq_one (MeasurableSet.iUnion fun m =>
      (measurableSet_noRun F hF n _).diff (measurableSet_noRun F hF n _))]
    filter_upwards [runs_recur F hF hind q hq0 (fun i => (hq i).ge) n] with ω hω
    obtain ⟨s, hs⟩ := hω.exists
    have hex : ∃ m, ω ∉ noRun F n (m + j + 1) := by
      refine ⟨s + n, fun h => ?_⟩
      obtain ⟨i, hi, hi'⟩ := h s (by omega)
      exact hi' (hs i hi)
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h, zero_add, noRun_of_lt F hj]; trivial
    · have h4 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [not_not] at h4
      rwa [show Nat.find hex - 1 + j + 1 = Nat.find hex + j by omega] at h4
  · intro a b hab
    have key : ∀ a b : ℕ, a < b → Disjoint (noRun F n (a + j) \ noRun F n (a + j + 1))
        (noRun F n (b + j) \ noRun F n (b + j + 1)) := by
      intro a b hab
      rw [Set.disjoint_left]
      rintro ω ⟨_, h2⟩ ⟨h3, _⟩
      exact h2 (noRun_antitone F n (by omega) h3)
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h
    · exact (key b a h).symm
  · exact fun m => (measurableSet_noRun F hF n _).diff (measurableSet_noRun F hF n _)

/-- **The mean wait for a run.** With independent rounds, each in `F` with chance `q > 0`, the mean number of rounds
up to and including the end of the first run of `n` is `(1 + q + … + q ^ (n − 1)) / q ^ n`. -/
theorem mean_wait_run (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ≥0∞)
    (hq0 : q ≠ 0) (hq : ∀ i, μ (F i) = q) (n : ℕ) :
    ∫⁻ ω, waitRun F n ω ∂μ = (∑ i ∈ range n, q ^ i) / q ^ n := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hq1 : q ≠ ⊤ := by rw [← hq 0]; exact measure_ne_top _ _
  rw [ENNReal.eq_div_iff (pow_ne_zero n hq0) (ENNReal.pow_ne_top hq1), lintegral_waitRun F hF n, mul_comm,
    ← ENNReal.tsum_mul_right]
  simp_rw [renewal F hF hind q hq n]
  rw [Summable.tsum_finsetSum fun j _ => CompleteLattice.summable]
  rw [← sum_range_reflect (fun i => q ^ i)]
  refine sum_congr rfl fun j hj => ?_
  rw [ENNReal.tsum_mul_right, tsum_first_run F hF hind q hq0 hq n j (mem_range.1 hj), one_mul]

/-- **The mean wait for a run, in closed form.** For `0 < q < 1` it is `(1 − q ^ n) / (q ^ n (1 − q))`. -/
theorem mean_wait_run_real (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hq : ∀ i, μ (F i) = ENNReal.ofReal q) (n : ℕ) :
    ∫⁻ ω, waitRun F n ω ∂μ = ENNReal.ofReal ((1 - q ^ n) / (q ^ n * (1 - q))) := by
  rw [mean_wait_run F hF hind _ (by simpa using hq0) hq n]
  have h1 : (1 - q ^ n) / (q ^ n * (1 - q)) = (∑ i ∈ range n, q ^ i) / q ^ n := by
    have h2 : q ^ n ≠ 0 := by positivity
    have h3 : 1 - q ≠ 0 := by linarith
    have h4 : (∑ i ∈ range n, q ^ i) * (1 - q) = 1 - q ^ n := geom_sum_mul_neg q n
    rw [← h4]; field_simp
  rw [h1, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hq0.le,
    ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  simp_rw [ENNReal.ofReal_pow hq0.le]

/-- **The wait is finite, almost surely.** -/
theorem run_certain (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (p : ℝ≥0∞)
    (hp : p ≠ 0) (hpF : ∀ i, p ≤ μ (F i)) (n : ℕ) : ∀ᵐ ω ∂μ, waitRun F n ω < ⊤ := by
  filter_upwards [runs_recur F hF hind p hp hpF n] with ω hω
  obtain ⟨s, hs⟩ := hω.exists
  exact (iInf₂_le s hs).trans_lt (ENNReal.natCast_lt_top _)

/-- **A run by round `T` is unlikely while `T` is far below `q ^ (−n)`.** The chance that a run of `n ≥ 1` is
complete within the first `T` rounds is at most `(T + 1 − n) q ^ n`, and so at most `T q ^ n`. -/
theorem run_by_le (F : ℕ → Set Ω) (hind : iIndepSet F μ) (q : ℝ≥0∞) (hq : ∀ i, μ (F i) ≤ q) (n T : ℕ) :
    μ (noRun F n T)ᶜ ≤ ((T + 1 - n : ℕ) : ℝ≥0∞) * q ^ n := by
  have h1 : (noRun F n T)ᶜ ⊆ ⋃ s ∈ range (T + 1 - n), ⋂ i ∈ Finset.Ico s (s + n), F i := by
    intro ω hω
    simp only [noRun, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_not] at hω
    obtain ⟨s, hs, hs'⟩ := hω
    simp only [Set.mem_iUnion, Set.mem_iInter, mem_range, Finset.mem_Ico, exists_prop]
    refine ⟨s, by omega, fun i hi => ?_⟩
    have := hs' (i - s) (by omega)
    rwa [show s + (i - s) = i by omega] at this
  calc μ (noRun F n T)ᶜ ≤ ∑ s ∈ range (T + 1 - n), μ (⋂ i ∈ Finset.Ico s (s + n), F i) :=
        (measure_mono h1).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _s ∈ range (T + 1 - n), q ^ n := by
        refine sum_le_sum fun s _ => ?_
        rw [hind.meas_biInter]
        calc ∏ i ∈ Finset.Ico s (s + n), μ (F i) ≤ ∏ _i ∈ Finset.Ico s (s + n), q :=
              prod_le_prod fun i _ => hq i
          _ = q ^ n := by simp
    _ = _ := by simp

/-- **No run for an enormous time.** The chance of no run of `n ≥ 1` within the first `T` rounds is at least
`1 − T q ^ n`. -/
theorem no_run_by (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq : ∀ i, μ (F i) ≤ ENNReal.ofReal q) (n T : ℕ) (hn : n ≠ 0) :
    1 - T * q ^ n ≤ μ.real (noRun F n T) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have h1 : μ.real (noRun F n T)ᶜ ≤ T * q ^ n := by
    have h2 := run_by_le F hind _ hq n T
    have h3 : ((T + 1 - n : ℕ) : ℝ≥0∞) * ENNReal.ofReal q ^ n ≤ ENNReal.ofReal (T * q ^ n) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hq0]
      gcongr
      omega
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h2.trans h3)
  rw [measureReal_compl (measurableSet_noRun F hF n T), probReal_univ] at h1
  linarith

/-- **The figures in the text.** At a failure chance of 1 in 100 a round, the mean wait
`(1 − q ^ n) / (q ^ n (1 − q))` is 100 rounds for a single failure, 1,010,100 for three in a row, and about
`1.01 × 10 ^ 22` for eleven in a row. -/
theorem wait_figures :
    (1 - (1 / 100 : ℝ) ^ 1) / ((1 / 100) ^ 1 * (1 - 1 / 100)) = 100 ∧
    (1 - (1 / 100 : ℝ) ^ 3) / ((1 / 100) ^ 3 * (1 - 1 / 100)) = 1010100 ∧
    (1 - (1 / 100 : ℝ) ^ 11) / ((1 / 100) ^ 11 * (1 - 1 / 100)) = 10101010101010101010100 := by
  norm_num

/-! ### 2. No sample certifies a sure bound (Proposition 11.22) -/

/-- (helper) Independent doses of the law `ρ`: the events `D t ∈ S` are independent, each with the chance `ρ S`. -/
theorem dose_events (ρ : Measure ℝ≥0) (D : ℕ → Ω → ℝ≥0) (hm : ∀ t, Measurable (D t)) (hind : iIndepFun D μ)
    (hlaw : ∀ t, μ.map (D t) = ρ) (S : Set ℝ≥0) (hS : MeasurableSet S) :
    (∀ t, MeasurableSet (D t ⁻¹' S)) ∧ iIndepSet (fun t => D t ⁻¹' S) μ ∧ ∀ t, μ (D t ⁻¹' S) = ρ S := by
  have h1 : ∀ t, MeasurableSet (D t ⁻¹' S) := fun t => hm t hS
  refine ⟨h1, ?_, fun t => by rw [← hlaw t, Measure.map_apply (hm t) hS]⟩
  rw [iIndepSet_iff_meas_biInter h1]
  intro J
  exact hind.meas_biInter fun i _ => ⟨S, hS, rfl⟩

/-- (helper) The chance that `n` tested doses are all in `S` is `ρ S ^ n`. -/
theorem chance_all_in (ρ : Measure ℝ≥0) (D : ℕ → Ω → ℝ≥0) (hm : ∀ t, Measurable (D t)) (hind : iIndepFun D μ)
    (hlaw : ∀ t, μ.map (D t) = ρ) (S : Set ℝ≥0) (hS : MeasurableSet S) (n : ℕ) :
    μ {ω | ∀ i < n, D i ω ∈ S} = ρ S ^ n := by
  obtain ⟨h1, h2, h3⟩ := dose_events ρ D hm hind hlaw S hS
  have h4 : {ω | ∀ i < n, D i ω ∈ S} = ⋂ i ∈ range n, D i ⁻¹' S := by
    ext ω; simp
  rw [h4, h2.meas_biInter]
  simp [h3]

/-- **A possible dose comes, and comes back.** Independent doses of one law: a set of positive chance is hit
infinitely often, almost surely. -/
theorem dose_recurs (ρ : Measure ℝ≥0) (D : ℕ → Ω → ℝ≥0) (hm : ∀ t, Measurable (D t)) (hind : iIndepFun D μ)
    (hlaw : ∀ t, μ.map (D t) = ρ) (S : Set ℝ≥0) (hS : MeasurableSet S) (hρ : ρ S ≠ 0) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, D t ω ∈ S := by
  obtain ⟨h1, h2, h3⟩ := dose_events ρ D hm hind hlaw S hS
  filter_upwards [runs_recur _ h1 h2 (ρ S) hρ (fun i => (h3 i).ge) 1] with ω hω
  exact hω.mono fun s hs => by simpa using hs 0 one_pos

/-- **Any level crosses.** Constant work of size `e` in every round meets independent doses of the law `ρ`, and some
dose above `x / e` is possible. Then any level `X` that counts at least the current round's harm, `X t ≥ e · D t`,
passes `x` in infinitely many rounds, almost surely, however fast it recovers. -/
theorem constant_work_crosses (ρ : Measure ℝ≥0) (D : ℕ → Ω → ℝ≥0) (hm : ∀ t, Measurable (D t))
    (hind : iIndepFun D μ) (hlaw : ∀ t, μ.map (D t) = ρ) (x e : ℝ≥0) (he : 0 < e) (hρ : ρ (Set.Ioi (x / e)) ≠ 0)
    (X : ℕ → Ω → ℝ≥0) (hX : ∀ t ω, e * D t ω ≤ X t ω) : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  filter_upwards [dose_recurs ρ D hm hind hlaw _ measurableSet_Ioi hρ] with ω hω
  refine hω.mono fun t ht => lt_of_lt_of_le ?_ (hX t ω)
  rw [Set.mem_Ioi, div_lt_iff₀ he, mul_comm] at ht
  exact ht

/-- The level of constant work: round `s` does work `e` with dose `D s`, and the share `h k` of it is left `k` rounds
later. -/
noncomputable def doseLevel (h : ℕ → ℝ≥0) (e : ℝ≥0) (D : ℕ → Ω → ℝ≥0) (t : ℕ) (ω : Ω) : ℝ≥0 :=
  ∑ s ∈ range (t + 1), h (t - s) * (e * D s ω)

omit mΩ in
/-- (helper) A level in which a new dose counts in full is at least the current round's harm. -/
theorem le_doseLevel (h : ℕ → ℝ≥0) (h0 : h 0 = 1) (e : ℝ≥0) (D : ℕ → Ω → ℝ≥0) (t : ℕ) (ω : Ω) :
    e * D t ω ≤ doseLevel h e D t ω := by
  have h1 : h (t - t) * (e * D t ω) ≤ ∑ s ∈ range (t + 1), h (t - s) * (e * D s ω) :=
    Finset.single_le_sum (f := fun s => h (t - s) * (e * D s ω)) (fun s _ => zero_le)
      (mem_range.2 (Nat.lt_succ_self t))
  rw [Nat.sub_self, h0, one_mul] at h1
  exact h1

/-- The law of a rare large dose: `0` with chance `a`, and `B` with chance `1 − a`. -/
noncomputable def rareDose (a : ℝ) (B : ℝ≥0) : Measure ℝ≥0 :=
  ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal (1 - a) • Measure.dirac B

/-- (helper) `rareDose` is a probability law. -/
theorem rareDose_prob (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (B : ℝ≥0) : IsProbabilityMeasure (rareDose a B) := by
  constructor
  simp [rareDose, ← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]

/-- (helper) A dose is within any bound below `B` with chance `a`. -/
theorem rareDose_low (a : ℝ) (y B : ℝ≥0) (h : y < B) : rareDose a B (Set.Iic y) = ENNReal.ofReal a := by
  simp [rareDose, measurableSet_Iic, Set.indicator, not_le.2 h]

/-- (helper) A dose is above any level below `B` with chance `1 − a`. -/
theorem rareDose_high (a : ℝ) (y B : ℝ≥0) (h : y < B) : rareDose a B (Set.Ioi y) = ENNReal.ofReal (1 - a) := by
  simp [rareDose, measurableSet_Ioi, Set.indicator, h]

/-- (helper) The chance `α ^ (1 / n)` of a clean unit is strictly between 0 and 1, and its `n`-th power is `α`. -/
theorem root_facts (n : ℕ) (hn : n ≠ 0) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    0 < α ^ (1 / (n : ℝ)) ∧ α ^ (1 / (n : ℝ)) < 1 ∧ (α ^ (1 / (n : ℝ))) ^ n = α := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  refine ⟨Real.rpow_pos_of_pos h0 _, Real.rpow_lt_one h0.le h1 (by positivity), ?_⟩
  rw [one_div]; exact Real.rpow_inv_natCast_pow h0.le hn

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
  obtain ⟨ha0, ha1, han⟩ := root_facts n hn α h0 h1
  have hclean : μ {ω | ∀ i < n, D i ω ≤ νbar} = ENNReal.ofReal α := by
    have h2 := chance_all_in _ D hm hind hlaw (Set.Iic νbar) measurableSet_Iic n
    rw [rareDose_low _ _ _ hB1, ← ENNReal.ofReal_pow ha0.le, han] at h2
    exact h2
  refine ⟨hclean, fun X hX => ?_⟩
  have hcross : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
    refine constant_work_crosses _ (fun t => D (n + t)) (fun t => hm _)
      (hind.precomp (g := fun t => n + t) (add_right_injective n)) (fun t => hlaw _) x e he ?_ X hX
    rw [rareDose_high _ _ _ hB2]
    simpa using ha1
  refine ⟨hcross, ?_⟩
  rw [← hclean]
  refine measure_congr ?_
  filter_upwards [hcross] with ω hω
  have h2 : ((∀ i < n, D i ω ≤ νbar) ∧ ∃ t, x < X t ω) ↔ ∀ i < n, D i ω ≤ νbar :=
    ⟨fun h => h.1, fun h => ⟨h, hω.exists⟩⟩
  exact h2

/-- **Such doses exist.** On the space of all sequences of doses, with the product measure, the coordinates are
independent, each with the law `ρ`. -/
theorem canonical_doses (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] :
    (∀ t : ℕ, Measurable fun ω : ℕ → ℝ≥0 => ω t) ∧
    iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ≥0) => ω t) (Measure.infinitePi fun _ : ℕ => ρ) ∧
    ∀ t : ℕ, (Measure.infinitePi fun _ : ℕ => ρ).map (fun ω => ω t) = ρ := by
  exact ⟨fun t => measurable_pi_apply t,
    iIndepFun_infinitePi (P := fun _ : ℕ => ρ) (X := fun _ : ℕ => id) fun _ => measurable_id,
    fun t => Measure.infinitePi_map_eval (fun _ : ℕ => ρ) t⟩

/-- **Proposition 11.22 with nothing left to assume.** For every sample size, `α`, bound, threshold, and size of work
there is a law of doses for which, on the product space, `n` tested units are all within the bound with chance exactly
`α`, and the level of constant work begun after the test passes the threshold in infinitely many rounds, almost surely,
whatever the course `h` of recovery, even if all of each dose is gone after one round. -/
theorem no_sample_certifies_concrete (n : ℕ) (hn : n ≠ 0) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (νbar x e : ℝ≥0)
    (he : 0 < e) : ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧
      Measure.infinitePi (fun _ : ℕ => ρ) {ω | ∀ i < n, ω i ≤ νbar} = ENNReal.ofReal α ∧
      ∀ h : ℕ → ℝ≥0, h 0 = 1 → ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => ρ),
        ∃ᶠ t in atTop, x < doseLevel h e (fun s (ω : ℕ → ℝ≥0) => ω (n + s)) t ω := by
  obtain ⟨ha0, ha1, -⟩ := root_facts n hn α h0 h1
  have hB : max νbar (x / e) < max νbar (x / e) + 1 := lt_add_of_pos_right _ one_pos
  have hρ := rareDose_prob _ ha0.le ha1.le (max νbar (x / e) + 1)
  obtain ⟨hm, hind, hlaw⟩ := canonical_doses (rareDose (α ^ (1 / (n : ℝ))) (max νbar (x / e) + 1))
  have key := no_sample_certifies n hn α h0 h1 νbar x e _ he ((le_max_left _ _).trans_lt hB)
    ((le_max_right _ _).trans_lt hB) _ hm hind hlaw
  exact ⟨_, hρ, key.1, fun h hh => (key.2 _ fun t ω =>
    le_doseLevel h hh e (fun s (ω : ℕ → ℝ≥0) => ω (n + s)) t ω).1⟩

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
  simp [wideDose, Measure.sum_apply _ (measurableSet_singleton _)]

/-- (helper) Every size of dose is possible. -/
theorem wideDose_high (y : ℝ≥0) : wideDose (Set.Ioi y) ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt y
  have h1 : y < (k : ℝ≥0) + 1 := hk.trans (lt_add_of_pos_right _ one_pos)
  rw [wideDose, Measure.sum_apply _ measurableSet_Ioi]
  intro h2
  have h3 := tsum_eq_zero_iff.1 h2 k
  simp [measurableSet_Ioi, Set.indicator, h1] at h3

/-- A dose of the law `ρ0` with chance `a`, and otherwise one of the law without a bound. -/
noncomputable def mixDose (a : ℝ) (ρ0 : Measure ℝ≥0) : Measure ℝ≥0 :=
  ENNReal.ofReal a • ρ0 + ENNReal.ofReal (1 - a) • wideDose

/-- (helper) `mixDose` is a probability law. -/
theorem mixDose_prob (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (ρ0 : Measure ℝ≥0) [IsProbabilityMeasure ρ0] :
    IsProbabilityMeasure (mixDose a ρ0) := by
  constructor
  simp [mixDose, ← ENNReal.ofReal_add h0 (sub_nonneg.2 h1)]

/-- (helper) Every size of dose is possible under it, however rare. -/
theorem mixDose_high (a : ℝ) (h1 : a < 1) (ρ0 : Measure ℝ≥0) (y : ℝ≥0) : mixDose a ρ0 (Set.Ioi y) ≠ 0 := by
  have h2 : ENNReal.ofReal (1 - a) ≠ 0 := by simpa using h1
  simp only [mixDose, add_apply, smul_apply, smul_eq_mul, ne_eq, add_eq_zero, mul_eq_zero, not_and,
    not_or]
  exact fun _ => ⟨h2, wideDose_high y⟩

/-- **A law without a bound defeats every threshold.** If every size of dose is possible, then almost surely, for
every size of work `e > 0` and every threshold `x` at once, a single round's harm `e · D t` passes `x` in infinitely
many rounds. -/
theorem unbounded_crosses_all (ρ : Measure ℝ≥0) (hρ : ∀ y, ρ (Set.Ioi y) ≠ 0) (D : ℕ → Ω → ℝ≥0)
    (hm : ∀ t, Measurable (D t)) (hind : iIndepFun D μ) (hlaw : ∀ t, μ.map (D t) = ρ) :
    ∀ᵐ ω ∂μ, ∀ e : ℝ≥0, 0 < e → ∀ x, ∃ᶠ t in atTop, x < e * D t ω := by
  have h1 : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ᶠ t in atTop, D t ω ∈ Set.Ioi (k : ℝ≥0) :=
    ae_all_iff.2 fun k => dose_recurs ρ D hm hind hlaw _ measurableSet_Ioi (hρ _)
  filter_upwards [h1] with ω hω e he x
  obtain ⟨k, hk⟩ := exists_nat_gt (x / e)
  refine (hω k).mono fun t ht => ?_
  have h2 := hk.trans (Set.mem_Ioi.1 ht)
  rwa [div_lt_iff₀ he, mul_comm] at h2

/-- **One law for every bound and every threshold.** There is a single law of doses under which `n` tested units are
all exactly zero with chance `α`, and constant work of any size at all passes every threshold infinitely often,
almost surely. -/
theorem one_law_defeats_every_bound (n : ℕ) (hn : n ≠ 0) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧
      Measure.infinitePi (fun _ : ℕ => ρ) {ω | ∀ i < n, ω i = 0} = ENNReal.ofReal α ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => ρ), ∀ e : ℝ≥0, 0 < e → ∀ x, ∃ᶠ t in atTop, x < e * ω t := by
  obtain ⟨ha0, ha1, han⟩ := root_facts n hn α h0 h1
  have hρ := mixDose_prob _ ha0.le ha1.le (Measure.dirac 0)
  obtain ⟨hm, hind, hlaw⟩ := canonical_doses (mixDose (α ^ (1 / (n : ℝ))) (Measure.dirac 0))
  refine ⟨_, hρ, ?_, unbounded_crosses_all _ (mixDose_high _ ha1 _) _ hm hind hlaw⟩
  have h2 := chance_all_in _ _ hm hind hlaw {0} (measurableSet_singleton _) n
  have h3 : mixDose (α ^ (1 / (n : ℝ))) (Measure.dirac 0) {0} = ENNReal.ofReal (α ^ (1 / (n : ℝ))) := by
    simp [mixDose, wideDose_zero]
  rw [h3, ← ENNReal.ofReal_pow ha0.le, han] at h2
  exact h2

/-- (helper) If a law `ρ` is at least the share `c` of the law `ρ0`, then `n` independent draws from `ρ` have at least
the share `c ^ n` of the law of `n` independent draws from `ρ0`. -/
theorem pow_smul_pi_le (ρ0 ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ0] [IsProbabilityMeasure ρ] (c : ℝ≥0∞)
    (h : c • ρ0 ≤ ρ) (n : ℕ) :
    c ^ n • Measure.pi (fun _ : Fin n => ρ0) ≤ Measure.pi (fun _ : Fin n => ρ) := by
  have h1 : (c ^ n • Measure.pi (fun _ : Fin n => ρ0)).toOuterMeasure
      ≤ OuterMeasure.pi fun _ : Fin n => ρ.toOuterMeasure := by
    rw [OuterMeasure.le_pi]
    intro s _
    calc (c ^ n • Measure.pi (fun _ : Fin n => ρ0)) (Set.univ.pi s) = ∏ i, c * ρ0 (s i) := by
          rw [smul_apply, Measure.pi_pi, prod_mul_distrib]; simp
      _ ≤ ∏ i, ρ (s i) := prod_le_prod fun i _ => by simpa using h (s i)
  refine Measure.le_iff.2 fun s hs => (h1 s).trans ?_
  rw [Measure.pi, toMeasure_apply _ _ hs]

/-- **No test tells a bounded law from an unbounded one.** A test sees `n` independent doses and certifies the class
with chance `φ` of what it saw. Take any law `ρ0`, however safe, and any `ε > 0`. There is a law under which every
size of dose is possible, so constant work of any size crosses every threshold with certainty, and which the test
certifies with chance at least `1 − ε` of the chance it gives `ρ0`. -/
theorem no_test_certifies (n : ℕ) (φ : (Fin n → ℝ≥0) → ℝ≥0∞) (ρ0 : Measure ℝ≥0) [IsProbabilityMeasure ρ0] (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) : ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧ (∀ y, ρ (Set.Ioi y) ≠ 0) ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => ρ), ∀ e : ℝ≥0, 0 < e → ∀ x, ∃ᶠ t in atTop, x < e * ω t) ∧
      ENNReal.ofReal (1 - ε) * ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ0)
        ≤ ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set a : ℝ := 1 - ε / (n + 1) with ha
  have h2 : ε / (n + 1) < 1 := by rw [div_lt_one hn]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have ha1 : a < 1 := by rw [ha]; linarith [div_pos hε0 hn]
  have hρ := mixDose_prob a ha0 ha1.le ρ0
  obtain ⟨hm, hind, hlaw⟩ := canonical_doses (mixDose a ρ0)
  refine ⟨mixDose a ρ0, hρ, mixDose_high a ha1 ρ0,
    unbounded_crosses_all _ (mixDose_high a ha1 ρ0) _ hm hind hlaw, ?_⟩
  have h3 : ENNReal.ofReal a • ρ0 ≤ mixDose a ρ0 := Measure.le_add_right le_rfl
  have h4 := pow_smul_pi_le ρ0 (mixDose a ρ0) _ h3 n
  have h5 : 1 - ε ≤ a ^ n := by
    have h6 := one_add_mul_le_pow (a := -(ε / (n + 1))) (by linarith) n
    have h7 : (n : ℝ) * (ε / (n + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ hn]; nlinarith
    calc 1 - ε ≤ 1 + n * -(ε / (n + 1)) := by linarith
      _ ≤ a ^ n := by rw [ha, sub_eq_add_neg]; exact h6
  calc ENNReal.ofReal (1 - ε) * ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ0)
      ≤ ENNReal.ofReal a ^ n * ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ0) := by
        rw [← ENNReal.ofReal_pow ha0]; gcongr
    _ = ∫⁻ d, φ d ∂(ENNReal.ofReal a ^ n • Measure.pi (fun _ : Fin n => ρ0)) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ _ := lintegral_mono' h4 le_rfl

/-- (helper) `n` draws from the law that is always zero are the zero record. -/
theorem pi_dirac_zero (n : ℕ) :
    Measure.pi (fun _ : Fin n => Measure.dirac (0 : ℝ≥0)) = Measure.dirac fun _ => 0 := by
  rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_dirac]

/-- **Any test that can pass a perfect record.** If a test certifies the class with chance at least `α` whenever all
`n` observed doses are zero, then for every `ε > 0` it certifies, with chance at least `(1 − ε) α`, some class on which
constant work of any size crosses every threshold with certainty. -/
theorem perfect_record_misleads (n : ℕ) (φ : (Fin n → ℝ≥0) → ℝ≥0∞) (α : ℝ≥0∞) (hφ : α ≤ φ fun _ => 0) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) : ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧
      (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => ρ), ∀ e : ℝ≥0, 0 < e → ∀ x, ∃ᶠ t in atTop, x < e * ω t) ∧
      ENNReal.ofReal (1 - ε) * α ≤ ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ) := by
  obtain ⟨ρ, h1, -, h3, h4⟩ := no_test_certifies n φ (Measure.dirac 0) ε hε0 hε1
  rw [pi_dirac_zero, lintegral_dirac] at h4
  exact ⟨ρ, h1, h3, le_trans (by gcongr) h4⟩

/-- **What a test of unsafe classes costs safe ones.** If a test certifies each class with unbounded doses with chance
at most `a`, then it certifies every class with chance at most `a`: the perfectly safe class, all of whose doses are
zero, included, so even a perfect record is certified with chance at most `a`. -/
theorem certificate_limit (n : ℕ) (φ : (Fin n → ℝ≥0) → ℝ≥0∞) (a : ℝ≥0∞)
    (h : ∀ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ → (∀ y, ρ (Set.Ioi y) ≠ 0) →
      ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ) ≤ a) :
    (∀ ρ0 : Measure ℝ≥0, IsProbabilityMeasure ρ0 → ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ0) ≤ a) ∧
      φ (fun _ => 0) ≤ a := by
  have key : ∀ ρ0 : Measure ℝ≥0, IsProbabilityMeasure ρ0 →
      ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ0) ≤ a := by
    intro ρ0 _
    have h1 : ∀ k : ℕ, ENNReal.ofReal (1 - 1 / ((k : ℝ) + 2)) * ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ0)
        ≤ a := by
      intro k
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      obtain ⟨ρ, hρ, hρ1, -, hρ2⟩ := no_test_certifies n φ ρ0 (1 / ((k : ℝ) + 2)) (by positivity)
        ((div_lt_one (by linarith)).2 hk)
      exact hρ2.trans (h ρ hρ hρ1)
    have h2 : Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp only [Function.comp_apply]; push_cast; ring_nf
    have h3 := ENNReal.Tendsto.mul_const (b := ∫⁻ d, φ d ∂Measure.pi (fun _ : Fin n => ρ0))
      (ENNReal.tendsto_ofReal h2) (Or.inl (by simp))
    simp only [sub_zero, ENNReal.ofReal_one, one_mul] at h3
    exact le_of_tendsto' h3 h1
  refine ⟨key, ?_⟩
  have h1 := key (Measure.dirac 0) inferInstance
  rwa [pi_dirac_zero, lintegral_dirac] at h1

/-- (helper) The first `M` doses of the sequence are `M` independent draws. -/
theorem first_doses (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] (M : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ρ).map (fun ω (i : Fin M) => ω i) = Measure.pi fun _ : Fin M => ρ := by
  obtain ⟨hm, hind, hlaw⟩ := canonical_doses ρ
  have h1 := hind.precomp (g := fun i : Fin M => (i : ℕ)) Fin.val_injective
  have h2 := (iIndepFun_iff_map_fun_eq_pi_map (fun i : Fin M => (hm i).aemeasurable)).1 h1
  rw [h2]
  congr 1
  funext i
  exact hlaw i

/-- **Testing for as long as one likes does not help.** A test looks at doses one after the other, and may certify the
class after any number `N` of them, when the record so far is in `A N`. If it ever certifies a class with unbounded
doses with chance at most `a`, then it ever certifies any class, however safe, with chance at most `a`. -/
theorem open_ended_test_limit (A : ∀ N : ℕ, Set (Fin N → ℝ≥0)) (hA : ∀ N, MeasurableSet (A N)) (a : ℝ≥0∞)
    (h : ∀ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ → (∀ y, ρ (Set.Ioi y) ≠ 0) →
      Measure.infinitePi (fun _ : ℕ => ρ) {ω | ∃ N, (fun i : Fin N => ω i) ∈ A N} ≤ a)
    (ρ0 : Measure ℝ≥0) [IsProbabilityMeasure ρ0] :
    Measure.infinitePi (fun _ : ℕ => ρ0) {ω | ∃ N, (fun i : Fin N => ω i) ∈ A N} ≤ a := by
  let T : ∀ M : ℕ, Set (Fin M → ℝ≥0) := fun M =>
    {d | ∃ N, ∃ hN : N ≤ M, (fun i : Fin N => d (Fin.castLE hN i)) ∈ A N}
  have hT : ∀ M, MeasurableSet (T M) := by
    intro M
    have h1 : T M = ⋃ N, ⋃ hN : N ≤ M, (fun (d : Fin M → ℝ≥0) (i : Fin N) => d (Fin.castLE hN i)) ⁻¹' A N := by
      ext d; simp [T]
    rw [h1]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iUnion fun hN =>
      (measurable_pi_iff.2 fun i => measurable_pi_apply _) (hA N)
  let S : ℕ → Set (ℕ → ℝ≥0) := fun M => (fun ω (i : Fin M) => ω i) ⁻¹' T M
  have hSmem : ∀ M ω, ω ∈ S M ↔ ∃ N ≤ M, (fun i : Fin N => ω i) ∈ A N := by
    intro M ω
    simp [S, T]
  have hS : ∀ (ρ : Measure ℝ≥0) [IsProbabilityMeasure ρ] (M : ℕ),
      ∫⁻ d, (T M).indicator (fun _ => (1 : ℝ≥0∞)) d ∂Measure.pi (fun _ : Fin M => ρ)
        = Measure.infinitePi (fun _ : ℕ => ρ) (S M) := by
    intro ρ _ M
    rw [lintegral_indicator (hT M), ← first_doses ρ M]
    simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul]
    exact Measure.map_apply (measurable_pi_iff.2 fun i => measurable_pi_apply _) (hT M)
  have hU : {ω : ℕ → ℝ≥0 | ∃ N, (fun i : Fin N => ω i) ∈ A N} = ⋃ M, S M := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hSmem]
    exact ⟨fun ⟨N, hN⟩ => ⟨N, N, le_rfl, hN⟩, fun ⟨_, N, _, hN⟩ => ⟨N, hN⟩⟩
  have hmono : Monotone S := by
    intro M M' hM ω hω
    rw [hSmem] at hω ⊢
    obtain ⟨N, hN, hN'⟩ := hω
    exact ⟨N, hN.trans hM, hN'⟩
  rw [hU, hmono.measure_iUnion]
  refine iSup_le fun M => ?_
  rw [← hS ρ0 M]
  refine (certificate_limit M _ a fun ρ hρ hρ1 => ?_).1 ρ0 inferInstance
  rw [hS ρ M]
  refine le_trans (measure_mono ?_) (h ρ hρ hρ1)
  rw [hU]
  exact Set.subset_iUnion S M

/-- **The mean wait for the dose the test missed.** With doses as in `no_sample_certifies`, the mean number of units up
to and including the first dose above `νbar` is `1 / p`, where `p = 1 − α ^ (1 / n)`. -/
theorem mean_wait_large_dose (n : ℕ) (hn : n ≠ 0) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (νbar B : ℝ≥0)
    (hB1 : νbar < B) (D : ℕ → Ω → ℝ≥0) (hm : ∀ t, Measurable (D t)) (hind : iIndepFun D μ)
    (hlaw : ∀ t, μ.map (D t) = rareDose (α ^ (1 / (n : ℝ))) B) :
    ∫⁻ ω, waitRun (fun t => {ω | νbar < D t ω}) 1 ω ∂μ = ENNReal.ofReal (1 / (1 - α ^ (1 / (n : ℝ)))) := by
  obtain ⟨ha0, ha1, -⟩ := root_facts n hn α h0 h1
  obtain ⟨h2, h3, h4⟩ := dose_events _ D hm hind hlaw (Set.Ioi νbar) measurableSet_Ioi
  simp_rw [rareDose_high _ _ _ hB1] at h4
  have h5 := mean_wait_run _ h2 h3 _ (by simpa using ha1) h4 1
  have h6 : (fun t => D t ⁻¹' Set.Ioi νbar) = fun t => {ω | νbar < D t ω} := rfl
  rw [h6] at h5
  rw [h5, ENNReal.ofReal_div_of_pos (by linarith)]
  simp

/-- **More tests push the date back in proportion, and never remove it.** The mean wait `1 / p` lies between
`n / ln (1 / α)` and `n / ln (1 / α) + 1`. -/
theorem mean_wait_bounds (n : ℕ) (hn : n ≠ 0) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    n / Real.log (1 / α) ≤ 1 / (1 - α ^ (1 / (n : ℝ))) ∧
    1 / (1 - α ^ (1 / (n : ℝ))) ≤ n / Real.log (1 / α) + 1 := by
  obtain ⟨ha0, ha1, -⟩ := root_facts n hn α h0 h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hL : 0 < Real.log (1 / α) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  set u : ℝ := Real.log (1 / α) / n with hu
  have hu0 : 0 < u := by positivity
  have h2 : α ^ (1 / (n : ℝ)) = Real.exp (-u) := by
    rw [Real.rpow_def_of_pos h0, hu, one_div α, Real.log_inv]; congr 1; ring
  have h3 : (n : ℝ) / Real.log (1 / α) = 1 / u := by rw [hu, one_div_div]
  rw [h3, h2]
  rw [h2] at ha1
  have h4 : 0 < 1 - Real.exp (-u) := by linarith
  constructor
  · exact one_div_le_one_div_of_le h4 (by linarith [Real.add_one_le_exp (-u)])
  · have h5 : Real.exp (-u) * (1 + u) ≤ 1 := by
      calc Real.exp (-u) * (1 + u) ≤ Real.exp (-u) * Real.exp u := by
            gcongr; linarith [Real.add_one_le_exp u]
        _ = 1 := by rw [← Real.exp_add]; simp
    rw [show 1 / u + 1 = (1 + u) / u by field_simp, div_le_div_iff₀ h4 hu0]
    nlinarith

/-! ### 3. Recovery by construction (Proposition 11.23(b)) -/

/-- The level after round `t`: `y s k` is what round `s`'s work still contributes `k` rounds later. -/
def lvl (y : ℕ → ℕ → ℝ) (t : ℕ) : ℝ := ∑ k ∈ range (t + 1), y (t - k) k

/-- **At most the last `D` rounds count.** Each unit of work adds at most `νbar`, and nothing is left of it after `D`
rounds. Then the level is at most `νbar` times the work of the last `D` rounds, on every path. -/
theorem level_le_window (D : ℕ) (νbar : ℝ) (y : ℕ → ℕ → ℝ) (w : ℕ → ℝ) (h1 : ∀ s k, k < D → y s k ≤ νbar * w s)
    (h2 : ∀ s k, D ≤ k → y s k ≤ 0) (t : ℕ) :
    lvl y t ≤ νbar * ∑ k ∈ range (min D (t + 1)), w (t - k) := by
  rw [lvl]
  have h3 : range (min D (t + 1)) ⊆ range (t + 1) := range_mono (min_le_right _ _)
  rw [← sum_sdiff h3]
  have h4 : ∑ k ∈ range (t + 1) \ range (min D (t + 1)), y (t - k) k ≤ 0 := by
    refine sum_nonpos fun k hk => h2 _ _ ?_
    have hk1 := (Finset.mem_sdiff.1 hk).2
    have hk2 := (Finset.mem_sdiff.1 hk).1
    rw [mem_range] at hk1 hk2
    omega
  have h5 : ∑ k ∈ range (min D (t + 1)), y (t - k) k ≤ ∑ k ∈ range (min D (t + 1)), νbar * w (t - k) := by
    refine sum_le_sum fun k hk => h1 _ _ ?_
    simp only [mem_range] at hk
    omega
  rw [mul_sum]
  linarith

/-- **Which schedules of work are safe on every path.** Among effects that add at most `νbar` a unit and end within
`D` rounds, a schedule `w` keeps every level at most `x` if and only if `νbar` times the work of any `D` rounds in a
row is at most `x`. -/
theorem term_safe_iff (D : ℕ) (νbar : ℝ) (hν : 0 ≤ νbar) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s) (x : ℝ) :
    (∀ y : ℕ → ℕ → ℝ, (∀ s k, 0 ≤ y s k) → (∀ s k, y s k ≤ νbar * w s) → (∀ s k, D ≤ k → y s k = 0) →
      ∀ t, lvl y t ≤ x) ↔ ∀ t, νbar * ∑ k ∈ range (min D (t + 1)), w (t - k) ≤ x := by
  constructor
  · intro h t
    have h1 := h (fun s k => if k < D then νbar * w s else 0)
      (fun s k => by split_ifs; exacts [mul_nonneg hν (hw s), le_rfl])
      (fun s k => by split_ifs; exacts [le_rfl, mul_nonneg hν (hw s)])
      (fun s k hk => ite_eq_right (not_lt.2 hk)) t
    refine le_trans (le_of_eq ?_) h1
    rw [lvl, mul_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext k; simp only [mem_range, mem_filter]; omega
  · intro h y _ h1 h2 t
    exact (level_le_window D νbar y w (fun s k _ => h1 s k) (fun s k hk => (h2 s k hk).le) t).trans (h t)

/-- **Constant work is safe up to `x / (νbar D)` (Proposition 11.23(b)).** On every path, in every round, the level of
constant work `e` is at most `νbar D e`. -/
theorem constant_work_safe (D : ℕ) (νbar e : ℝ) (hν : 0 ≤ νbar) (he : 0 ≤ e) (y : ℕ → ℕ → ℝ)
    (h1 : ∀ s k, k < D → y s k ≤ νbar * e) (h2 : ∀ s k, D ≤ k → y s k ≤ 0) (t : ℕ) :
    lvl y t ≤ νbar * D * e := by
  refine (level_le_window D νbar y (fun _ => e) h1 h2 t).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]
  have h3 : ((min D (t + 1) : ℕ) : ℝ) ≤ D := by exact_mod_cast min_le_left _ _
  gcongr

/-- **And no more is safe.** If every unit's effect is exactly `νbar` for `D ≥ 1` rounds, constant work `e` is at level
`νbar D e` in every round from round `D − 1` on, so any `e` with `νbar D e > x` is over the threshold by then. -/
theorem constant_work_attains_level (D : ℕ) (νbar e : ℝ) (y : ℕ → ℕ → ℝ)
    (hy : ∀ s k, y s k = if k < D then νbar * e else 0) (t : ℕ) (ht : D ≤ t + 1) : lvl y t = νbar * D * e := by
  rw [lvl]
  simp_rw [hy]
  rw [← sum_filter]
  have h1 : (range (t + 1)).filter (fun k => k < D) = range D := by
    ext k; simp only [mem_range, mem_filter]; omega
  rw [h1, sum_const, card_range, nsmul_eq_mul]
  ring

/-- **Proposition 11.23(b) as one statement.** With `D ≥ 1` and `νbar > 0`, constant work `e ≥ 0` keeps the level at
most `x` on every path if and only if `e ≤ x / (νbar D)`. -/
theorem constant_work_iff (D : ℕ) (hD : 1 ≤ D) (νbar e x : ℝ) (hν : 0 < νbar) (he : 0 ≤ e) :
    (∀ y : ℕ → ℕ → ℝ, (∀ s k, 0 ≤ y s k) → (∀ s k, y s k ≤ νbar * e) → (∀ s k, D ≤ k → y s k = 0) →
      ∀ t, lvl y t ≤ x) ↔ e ≤ x / (νbar * D) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [le_div_iff₀ (by positivity)]
  constructor
  · intro h
    have h1 := h (fun s k => if k < D then νbar * e else 0)
      (fun s k => by split_ifs; exacts [by positivity, le_rfl])
      (fun s k => by split_ifs; exacts [le_rfl, by positivity])
      (fun s k hk => ite_eq_right (not_lt.2 hk)) (D - 1)
    rw [constant_work_attains_level D νbar e _ (fun _ _ => rfl) (D - 1) (by omega)] at h1
    linarith
  · intro h y _ h1 h2 t
    have := constant_work_safe D νbar e hν.le he y (fun s k _ => h1 s k) (fun s k hk => (h2 s k hk).le) t
    linarith

/-- **Terms may differ.** Round `s` makes the admissions `Adm s`. Admission `j` is metered at `a j`, contributes at most
that, and ends after its own term `d j ≤ D`. If each round's metered amounts add up to at most `νbar e`, the level is
at most `νbar D e` in every round, on every path. -/
theorem varying_terms_safe {ι : Type*} (Adm : ℕ → Finset ι) (a : ι → ℝ) (d : ι → ℕ) (y : ι → ℕ → ℝ) (D : ℕ)
    (νbar e : ℝ) (hν : 0 ≤ νbar) (he : 0 ≤ e) (hd : ∀ j, d j ≤ D) (h1 : ∀ j k, y j k ≤ a j)
    (h2 : ∀ j k, d j ≤ k → y j k ≤ 0) (h3 : ∀ s, ∑ j ∈ Adm s, a j ≤ νbar * e) (t : ℕ) :
    lvl (fun s k => ∑ j ∈ Adm s, y j k) t ≤ νbar * D * e := by
  exact constant_work_safe D νbar e hν he _ (fun s k _ => (sum_le_sum fun j _ => h1 j k).trans (h3 s))
    (fun _ k hk => sum_nonpos fun j _ => h2 j k ((hd j).trans hk)) t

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
  intro i
  induction i with
  | zero => intro t _; simpa [booked] using hx
  | succ i ih =>
    intro t ht
    have h1 : booked τ d g (i + 1) t = booked τ d g i t + if t < τ i + d i then g i else 0 := by
      simp only [booked, sum_range_succ]
    rw [h1]
    rcases hgate i with h | h
    · simp only [h, ite_self, add_zero]
      exact ih t fun j hj => ht j (by omega)
    · have h2 : booked τ d g i t ≤ booked τ d g i (τ i) := by
        refine sum_le_sum fun j _ => ?_
        have h3 := ht i (by omega)
        split_ifs with h4 h5
        · exact le_rfl
        · omega
        · exact hg j
        · exact le_rfl
      have h3 : (if t < τ i + d i then g i else 0) ≤ g i := by
        split_ifs; exacts [le_rfl, hg i]
      linarith

/-- **What is on the books bounds the harm.** If admission `j` contributes at most its metered amount while its term
runs, and nothing after it, then the true level from the first `i` admissions is at most `x` in every round. -/
theorem gate_holds (τ d : ℕ → ℕ) (g : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x) (hg : ∀ i, 0 ≤ g i)
    (hgate : ∀ i, g i = 0 ∨ booked τ d g i (τ i) + g i ≤ x) (y : ℕ → ℕ → ℝ) (h1 : ∀ j k, y j k ≤ g j)
    (h2 : ∀ j k, d j ≤ k → y j k ≤ 0) (i t : ℕ) (ht : ∀ j < i, τ j ≤ t) : ∑ j ∈ range i, y j (t - τ j) ≤ x := by
  refine le_trans (sum_le_sum fun j hj => ?_) (gate_books_le τ d g x hx hg hgate i t ht)
  have h3 := ht j (mem_range.1 hj)
  split_ifs with h4
  · exact h1 j _
  · exact h2 j _ (by omega)

/-- The gate itself: the request `r i` is admitted in full if what is on the books plus `r i` is at most `x`, and is
refused otherwise. -/
noncomputable def gated (x : ℝ) (τ d : ℕ → ℕ) (r : ℕ → ℝ) (i : ℕ) : ℝ :=
  if (∑ j : Fin i, if τ i < τ j + d j then gated x τ d r j else 0) + r i ≤ x then r i else 0
termination_by i
decreasing_by all_goals exact j.isLt

/-- (helper) The gate's rule, read off its books. -/
theorem gated_eq (x : ℝ) (τ d : ℕ → ℕ) (r : ℕ → ℝ) (i : ℕ) :
    gated x τ d r i = if booked τ d (gated x τ d r) i (τ i) + r i ≤ x then r i else 0 := by
  rw [gated, booked, ← Fin.sum_univ_eq_sum_range (fun j => if τ i < τ j + d j then gated x τ d r j else 0) i]

/-- **The gate works for every stream of requests (Proposition 11.23(a)).** Whatever is asked for, in whatever order,
with whatever terms, the level from what it admits is at most `x` in every round, on every path. -/
theorem gated_holds (x : ℝ) (hx : 0 ≤ x) (τ d : ℕ → ℕ) (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (y : ℕ → ℕ → ℝ)
    (h1 : ∀ j k, y j k ≤ gated x τ d r j) (h2 : ∀ j k, d j ≤ k → y j k ≤ 0) (i t : ℕ) (ht : ∀ j < i, τ j ≤ t) :
    ∑ j ∈ range i, y j (t - τ j) ≤ x := by
  refine gate_holds τ d (gated x τ d r) x hx (fun i => ?_) (fun i => ?_) y h1 h2 i t ht
  · rw [gated_eq]; split_ifs; exacts [hr i, le_rfl]
  · rw [gated_eq]; split_ifs with h
    · exact Or.inr h
    · exact Or.inl rfl

/-- **It never refuses what fits.** Requests come in order of rounds, with terms at most `D ≥ 1`, and each round's
requests add up to at most `c`, where `D c ≤ x`. Then every request is admitted in full. With `c = νbar e`, this is
constant work of any size up to `x / (νbar D)`. -/
theorem gate_never_refuses (x c : ℝ) (τ d : ℕ → ℕ) (hτ : Monotone τ) (D : ℕ) (hD : 1 ≤ D) (hd : ∀ j, d j ≤ D)
    (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (hc : ∀ i u, ∑ j ∈ (range i).filter (fun j => τ j = u), r j ≤ c)
    (hx : D * c ≤ x) (i : ℕ) : gated x τ d r i = r i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [gated_eq, ite_eq_left]
    have hc0 : 0 ≤ c := (sum_nonneg fun j _ => hr j).trans (hc 0 0)
    have h1 : booked τ d (gated x τ d r) i (τ i) + r i
        ≤ ∑ j ∈ (range (i + 1)).filter (fun j => τ i < τ j + D), r j := by
      rw [sum_filter, sum_range_succ, ite_eq_left (by omega)]
      refine add_le_add (sum_le_sum fun j hj => ?_) le_rfl
      rw [ih j (mem_range.1 hj)]
      have := hd j
      split_ifs
      · exact le_rfl
      · omega
      · exact hr j
      · exact le_rfl
    have h2 : ∀ j ∈ (range (i + 1)).filter (fun j => τ i < τ j + D), τ j ∈ Finset.Ico (τ i + 1 - D) (τ i + 1) := by
      intro j hj
      simp only [mem_filter, mem_range] at hj
      have := hτ (Nat.lt_succ_iff.1 hj.1)
      simp only [Finset.mem_Ico]; omega
    calc booked τ d (gated x τ d r) i (τ i) + r i
        ≤ ∑ j ∈ (range (i + 1)).filter (fun j => τ i < τ j + D), r j := h1
      _ = ∑ u ∈ Finset.Ico (τ i + 1 - D) (τ i + 1),
            ∑ j ∈ ((range (i + 1)).filter (fun j => τ i < τ j + D)).filter (fun j => τ j = u), r j :=
          (sum_fiberwise_of_maps_to h2 _).symm
      _ ≤ ∑ _u ∈ Finset.Ico (τ i + 1 - D) (τ i + 1), c := by
          refine sum_le_sum fun u _ => le_trans ?_ (hc (i + 1) u)
          exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _)) fun j _ _ => hr j
      _ ≤ D * c := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
          have : ((τ i + 1 - (τ i + 1 - D) : ℕ) : ℝ) ≤ D := by exact_mod_cast (by omega)
          gcongr
      _ ≤ x := hx

/-- **One request a round (Proposition 11.23(b)).** The gate admits constant work `e` in every round, forever, when `e
≤ x / (νbar D)`. -/
theorem gate_admits_constant_work (x νbar e : ℝ) (hν : 0 < νbar) (he : 0 ≤ e) (D : ℕ) (hD : 1 ≤ D)
    (d : ℕ → ℕ) (hd : ∀ j, d j ≤ D) (hx : e ≤ x / (νbar * D)) (i : ℕ) :
    gated x id d (fun _ => νbar * e) i = νbar * e := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [le_div_iff₀ (by positivity)] at hx
  refine gate_never_refuses x (νbar * e) id d monotone_id D hD hd _ (fun _ => by positivity) (fun i u => ?_)
    (by linarith) i
  have h1 : (range i).filter (fun j => id j = u) ⊆ {u} := by
    intro j hj
    simpa using (mem_filter.1 hj).2
  calc ∑ _j ∈ (range i).filter (fun j => id j = u), νbar * e ≤ ∑ _j ∈ ({u} : Finset ℕ), νbar * e :=
        sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => by positivity
    _ = νbar * e := by simp

/-! ### 5. A gate that sometimes fails -/

/-- **Only a long enough outage crosses.** After a round in which the gate works the level is at most `h`, and in a
round in which it fails at most `b ≥ 0` is added. If the level ever passes `h + n b`, the last `n + 1` rounds were all
failures. -/
theorem over_needs_run (X : ℕ → ℝ) (Fail : ℕ → Prop) (h b : ℝ) (hb : 0 ≤ b) (h0 : X 0 ≤ h)
    (h1 : ∀ t, ¬ Fail t → X (t + 1) ≤ h) (h2 : ∀ t, Fail t → X (t + 1) ≤ X t + b) :
    ∀ (n t : ℕ), h + n * b < X t → ∃ s : ℕ, s + (n + 1) = t ∧ ∀ i < n + 1, Fail (s + i) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    simp only [Nat.cast_zero, zero_mul, add_zero] at ht
    rcases t with _ | t
    · linarith
    · refine ⟨t, by omega, fun i hi => ?_⟩
      by_contra hc
      rw [show t + i = t by omega] at hc
      linarith [h1 t hc]
  | succ n ih =>
    intro t ht
    push_cast at ht
    have hnb : 0 ≤ (n : ℝ) * b := by positivity
    rcases t with _ | t
    · linarith
    · have hF : Fail t := by
        by_contra hc
        linarith [h1 t hc]
      obtain ⟨s, hs, hs'⟩ := ih t (by linarith [h2 t hF])
      refine ⟨s, by omega, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (n + 1) with h3 | h3
      · exact hs' i h3
      · rwa [show s + i = t by omega]

/-- **Headroom buys enormous time.** The gate fails in each round independently with chance `q` or less. Its headroom
covers `n` failed rounds in a row, `h + n b ≤ x`. Then the chance that the level has passed `x` by round `T` is at most
`T q ^ (n + 1)`. -/
theorem headroom_buys_time (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ)
    (hq0 : 0 ≤ q) (hq : ∀ i, μ (F i) ≤ ENNReal.ofReal q) (X : ℕ → Ω → ℝ) (h b x : ℝ) (hb : 0 ≤ b)
    (h0 : ∀ ω, X 0 ω ≤ h) (h1 : ∀ t ω, ω ∉ F t → X (t + 1) ω ≤ h) (h2 : ∀ t ω, ω ∈ F t → X (t + 1) ω ≤ X t ω + b)
    (n : ℕ) (hx : h + n * b ≤ x) (T : ℕ) : μ.real {ω | ∃ t ≤ T, x < X t ω} ≤ T * q ^ (n + 1) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have h3 : {ω | ∃ t ≤ T, x < X t ω} ⊆ (noRun F (n + 1) T)ᶜ := by
    rintro ω ⟨t, ht, hxt⟩ hno
    obtain ⟨s, hs, hs'⟩ := over_needs_run (fun t => X t ω) (fun t => ω ∈ F t) h b hb (h0 ω)
      (fun t => h1 t ω) (fun t => h2 t ω) n t (hx.trans_lt hxt)
    obtain ⟨i, hi, hi'⟩ := hno s (by omega)
    exact hi' (hs' i hi)
  have h4 := no_run_by F hF hind q hq0 hq (n + 1) T (Nat.succ_ne_zero n)
  have h5 := measureReal_mono (μ := μ) h3
  rw [measureReal_compl (measurableSet_noRun F hF _ T), probReal_univ] at h5
  linarith

/-- **And never forever.** If each failed round adds at least `b > 0` to a level that is never negative, then however
large the threshold, the level passes it in infinitely many rounds, almost surely. -/
theorem headroom_never_forever (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (p : ℝ≥0∞)
    (hp : p ≠ 0) (hpF : ∀ i, p ≤ μ (F i)) (X : ℕ → Ω → ℝ) (b x : ℝ) (hb : 0 < b) (h0 : ∀ t ω, 0 ≤ X t ω)
    (h1 : ∀ t ω, ω ∈ F t → X t ω + b ≤ X (t + 1) ω) : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  obtain ⟨n, hn⟩ := exists_nat_gt (x / b)
  rw [div_lt_iff₀ hb] at hn
  filter_upwards [runs_recur F hF hind p hp hpF n] with ω hω
  refine (tendsto_atTop_mono (fun s => Nat.le_add_right s n) tendsto_id).frequently (hω.mono fun s hs => ?_)
  have h2 : ∀ m ≤ n, (m : ℝ) * b ≤ X (s + m) ω := by
    intro m
    induction m with
    | zero => intro _; simpa using h0 s ω
    | succ m ih =>
      intro hm
      have h3 := ih (by omega)
      have h4 := h1 (s + m) ω (hs m (by omega))
      push_cast
      rw [show s + (m + 1) = s + m + 1 by ring]
      linarith
  exact hn.trans_le (h2 n le_rfl)

/-! ### 6. Headroom that grows -/

/-- **Headroom that grows like a logarithm is enough.** If for all large `t` an outage beginning in round `t` must last
at least `(1 + η) ln t / ln (1 / q)` rounds to cross, the chances of such outages have a finite sum. -/
theorem headroom_summable (q η : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hη : 0 < η) (n : ℕ → ℕ)
    (hn : ∀ᶠ t : ℕ in atTop, (1 + η) * Real.log t / Real.log (1 / q) ≤ n t) : Summable fun t => q ^ n t := by
  have hL : 0 < Real.log (1 / q) := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  have hs : Summable fun t : ℕ => ((t : ℝ) ^ (1 + η))⁻¹ := Real.summable_nat_rpow_inv.2 (by linarith)
  refine hs.of_norm_bounded_eventually_nat ?_
  filter_upwards [hn, eventually_ge_atTop 1] with t ht ht1
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_neg ht0.le, Real.rpow_def_of_pos ht0,
    ← Real.rpow_natCast, Real.rpow_def_of_pos hq0]
  rw [div_le_iff₀ hL] at ht
  rw [one_div, Real.log_inv] at ht
  exact Real.exp_le_exp.2 (by linarith)

/-- **The logarithm is the exact order.** If for all large `t` an outage of at most `ln t / ln (1 / q)` rounds is enough
to cross, the chances of such outages have an infinite sum. -/
theorem headroom_not_summable (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ → ℕ)
    (hn : ∀ᶠ t : ℕ in atTop, (n t : ℝ) ≤ Real.log t / Real.log (1 / q)) : ¬ Summable fun t => q ^ n t := by
  have hL : 0 < Real.log (1 / q) := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  intro hs
  refine Real.not_summable_natCast_inv (hs.of_norm_bounded_eventually_nat ?_)
  filter_upwards [hn, eventually_ge_atTop 1] with t ht ht1
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht1
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast, Real.rpow_def_of_pos hq0]
  rw [le_div_iff₀ hL, one_div, Real.log_inv] at ht
  calc (t : ℝ)⁻¹ = Real.exp (-Real.log t) := by rw [Real.exp_neg, Real.exp_log ht0]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- **What a finite sum buys.** Rounds fail independently with chance `q`, and an outage beginning in round `t` crosses
only if it lasts `n t` rounds. If `∑ q ^ n t` is finite, then almost surely only finitely many outages ever cross, and
for every `ε > 0` there is a round from which on the chance of ever crossing is at most `ε`. -/
theorem growing_headroom (F : ℕ → Set Ω) (hind : iIndepSet F μ) (q : ℝ) (hq0 : 0 ≤ q)
    (hq : ∀ i, μ (F i) ≤ ENNReal.ofReal q) (n : ℕ → ℕ) (hs : Summable fun t => q ^ n t) :
    (∀ᵐ ω ∂μ, ∀ᶠ t in atTop, ∃ i < n t, ω ∉ F (t + i)) ∧
    ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ t0, μ {ω | ∃ t, t0 ≤ t ∧ ∀ i < n t, ω ∈ F (t + i)} ≤ ε := by
  set E : ℕ → Set Ω := fun t => {ω | ∀ i < n t, ω ∈ F (t + i)} with hE
  have h1 : ∀ t, μ (E t) ≤ ENNReal.ofReal (q ^ n t) := by
    intro t
    have h2 : E t = ⋂ i ∈ Finset.Ico t (t + n t), F i := by
      ext ω
      simp only [hE, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Ico]
      constructor
      · intro h i hi
        have := h (i - t) (by omega)
        rwa [show t + (i - t) = i by omega] at this
      · exact fun h i hi => h _ ⟨by omega, by omega⟩
    rw [h2, hind.meas_biInter]
    calc ∏ i ∈ Finset.Ico t (t + n t), μ (F i) ≤ ∏ _i ∈ Finset.Ico t (t + n t), ENNReal.ofReal q :=
          prod_le_prod fun i _ => hq i
      _ = ENNReal.ofReal (q ^ n t) := by simp [ENNReal.ofReal_pow hq0]
  have h3 : ∑' t, μ (E t) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  constructor
  · filter_upwards [ae_eventually_notMem h3] with ω hω
    filter_upwards [hω] with t ht
    by_contra hc
    push Not at hc
    exact ht hc
  · intro ε hε
    have h4 := ENNReal.tendsto_sum_nat_add (fun t => μ (E t)) h3
    obtain ⟨t0, ht0⟩ := (h4.eventually_le_const (pos_iff_ne_zero.2 hε)).exists
    refine ⟨t0, le_trans ?_ ht0⟩
    refine le_trans (measure_mono ?_) (measure_iUnion_le fun t => E (t + t0))
    rintro ω ⟨t, ht, h5⟩
    exact Set.mem_iUnion.2 ⟨t - t0, by rw [Nat.sub_add_cancel ht]; exact h5⟩

/-- **Work that falls like one over the logarithm closes the gap.** The room above the level the gate holds is `H > 0`.
In a failed round `t` at most `c / ln t` enters. An outage beginning in round `t` that crosses lasts at least `n t`
rounds, where `n t · c / ln t ≥ H`. If `(1 + η) c ≤ H ln (1 / q)` for some `η > 0`, then `∑ q ^ n t` is finite, and
`growing_headroom` applies. -/
theorem log_decline_closes_gap (q η c H : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hη : 0 < η) (hc : 0 < c)
    (hcH : (1 + η) * c ≤ H * Real.log (1 / q)) (n : ℕ → ℕ)
    (hn : ∀ᶠ t : ℕ in atTop, H ≤ n t * (c / Real.log t)) : Summable fun t => q ^ n t := by
  have hL : 0 < Real.log (1 / q) := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  refine headroom_summable q η hq0 hq1 hη n ?_
  filter_upwards [hn, eventually_ge_atTop 2] with t ht ht2
  have ht0 : (1 : ℝ) < t := by exact_mod_cast ht2
  have hlt : 0 < Real.log t := Real.log_pos ht0
  rw [mul_div_assoc', le_div_iff₀ hlt] at ht
  rw [div_le_iff₀ hL]
  have h1 : (1 + η) * Real.log t * c ≤ (n t * Real.log (1 / q)) * c := by nlinarith
  exact le_of_mul_le_mul_right h1 hc

/-- (helper) Independent rounds: events about disjoint blocks of rounds are independent. -/
theorem blocks_independent (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ)
    (J : ℕ → Finset ℕ) (hJ : ∀ j k, j ≠ k → Disjoint (J j) (J k)) : iIndepSet (fun k => ⋂ i ∈ J k, F i) μ := by
  rw [iIndepSet_iff_meas_biInter fun k => Finset.measurableSet_biInter _ fun i _ => hF i]
  intro K
  rw [← Finset.set_biInter_biUnion, hind.meas_biInter, Finset.prod_biUnion fun j _ k _ hjk => hJ j k hjk]
  exact prod_congr rfl fun k _ => (hind.meas_biInter _).symm

/-- (helper) One step of `ln ln`: if `L m ≤ ln s`, then `L (ln ln (s + m) − ln ln s) ≤ 1 / s`. -/
theorem loglog_step (s m L : ℝ) (hs : 1 < s) (hm : 0 ≤ m) (hL : 0 < L) (h : m * L ≤ Real.log s) :
    L * (Real.log (Real.log (s + m)) - Real.log (Real.log s)) ≤ 1 / s := by
  have hs0 : 0 < s := by linarith
  have hl : 0 < Real.log s := Real.log_pos hs
  have hl' : 0 < Real.log (s + m) := Real.log_pos (by linarith)
  have h1 : Real.log (s + m) - Real.log s ≤ m / s := by
    rw [← Real.log_div (by linarith) hs0.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < (s + m) / s by positivity)
    have h2 : (s + m) / s - 1 = m / s := by field_simp; ring
    linarith
  have h3 : Real.log (Real.log (s + m)) - Real.log (Real.log s)
      ≤ (Real.log (s + m) - Real.log s) / Real.log s := by
    rw [← Real.log_div hl'.ne' hl.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log (s + m) / Real.log s by positivity)
    have h2 : Real.log (s + m) / Real.log s - 1 = (Real.log (s + m) - Real.log s) / Real.log s := by
      field_simp
    linarith
  calc L * (Real.log (Real.log (s + m)) - Real.log (Real.log s))
      ≤ L * ((m / s) / Real.log s) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) hL.le
        gcongr
    _ = (m * L) / Real.log s * (1 / s) := by ring
    _ ≤ 1 * (1 / s) := by
        gcongr
        rw [div_le_one hl]; exact h
    _ = 1 / s := one_mul _

/-- **Headroom that grows no faster than `ln t / ln (1 / q)` is not enough.** Rounds fail independently, each with
chance at least `q`. If for all large `t` an outage beginning in round `t` crosses once it lasts `n t ≥ 1` rounds, with
`n t ≤ ln t / ln (1 / q)`, then almost surely such outages come infinitely often. With `headroom_summable`, the exact
rate of headroom that closes the gap is `ln t / ln (1 / q)`. -/
theorem slow_headroom_fails (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hq : ∀ i, ENNReal.ofReal q ≤ μ (F i)) (n : ℕ → ℕ)
    (hn1 : ∀ᶠ t in atTop, 1 ≤ n t) (hn : ∀ᶠ t : ℕ in atTop, (n t : ℝ) ≤ Real.log t / Real.log (1 / q)) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, ∀ i < n t, ω ∈ F (t + i) := by
  have hL : 0 < Real.log (1 / q) := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 ((hn1.and hn).and (eventually_ge_atTop 2))
  -- outages are looked for one after the other, each beginning where the last one would have ended
  obtain ⟨s, hs00, hs1⟩ : ∃ s : ℕ → ℕ, s 0 = t0 ∧ ∀ k, s (k + 1) = s k + n (s k) :=
    ⟨fun k => Nat.rec t0 (fun _ u => u + n u) k, rfl, fun _ => rfl⟩
  have hsk : ∀ k, t0 + k ≤ s k := by
    intro k
    induction k with
    | zero => rw [hs00]; exact le_rfl
    | succ k ih =>
      have := (ht0 (s k) (by omega)).1.1
      rw [hs1]; omega
  have hsm : Monotone s := monotone_nat_of_le_succ fun k => by rw [hs1]; omega
  have hst : Tendsto s atTop atTop := tendsto_atTop_mono (fun k => (Nat.le_add_left k t0).trans (hsk k)) tendsto_id
  have hs2 : ∀ k : ℕ, (1 : ℝ) < (s k : ℝ) := fun k => by
    have h1 := (ht0 (s k) (by have := hsk k; omega)).2
    exact_mod_cast (show 1 < s k from h1)
  let J : ℕ → Finset ℕ := fun k => Finset.Ico (s k) (s k + n (s k))
  have hJ : ∀ j k, j ≠ k → Disjoint (J j) (J k) := by
    have key : ∀ j k, j < k → Disjoint (J j) (J k) := by
      intro j k hjk
      have h1 : s j + n (s j) ≤ s k := by rw [← hs1]; exact hsm hjk
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [J, Finset.mem_Ico] at ha hb
      omega
    intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact key j k h
    · exact (key k j h).symm
  have hEind := blocks_independent F hF hind J hJ
  have hEm : ∀ k, MeasurableSet (⋂ i ∈ J k, F i) := fun k => Finset.measurableSet_biInter _ fun i _ => hF i
  have hlow : ∀ k, ENNReal.ofReal (1 / (s k : ℝ)) ≤ μ (⋂ i ∈ J k, F i) := by
    intro k
    have h1 := (ht0 (s k) (by have := hsk k; omega)).1.2
    have h2 : (0 : ℝ) < s k := by linarith [hs2 k]
    rw [hind.meas_biInter]
    calc ENNReal.ofReal (1 / (s k : ℝ)) ≤ ENNReal.ofReal (q ^ n (s k)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ hL, one_div q, Real.log_inv] at h1
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0, one_div]
          calc (s k : ℝ)⁻¹ = Real.exp (-Real.log (s k)) := by rw [Real.exp_neg, Real.exp_log h2]
            _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      _ = ∏ _i ∈ J k, ENNReal.ofReal q := by simp [J, ENNReal.ofReal_pow hq0.le]
      _ ≤ ∏ i ∈ J k, μ (F i) := prod_le_prod fun i _ => hq i
  have hdiv : ¬ Summable fun k => 1 / (s k : ℝ) := by
    rw [not_summable_iff_tendsto_nat_atTop_of_nonneg fun k => by positivity]
    have h1 : ∀ K, Real.log (1 / q) * (Real.log (Real.log (s K)) - Real.log (Real.log (s 0)))
        ≤ ∑ k ∈ range K, 1 / (s k : ℝ) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [sum_range_succ]
        have h2 := (ht0 (s K) (by have := hsk K; omega)).1.2
        rw [le_div_iff₀ hL] at h2
        have h3 := loglog_step (s K) (n (s K)) _ (hs2 K) (Nat.cast_nonneg _) hL h2
        have h4 : ((s (K + 1) : ℕ) : ℝ) = (s K : ℝ) + n (s K) := by rw [hs1]; push_cast; rfl
        rw [← h4] at h3
        linarith
    refine tendsto_atTop_mono h1 (Tendsto.const_mul_atTop hL ?_)
    exact tendsto_atTop_add_const_right _ _
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hst)))
  have hsum : ∑' k, μ (⋂ i ∈ J k, F i) = ⊤ := by
    by_contra hne
    have h1 : ∑' k, ENNReal.ofReal (1 / (s k : ℝ)) ≠ ⊤ := ne_top_of_le_ne_top hne (tsum_le_tsum hlow)
    refine hdiv ((ENNReal.summable_toReal h1).congr fun k => ?_)
    exact ENNReal.toReal_ofReal (by positivity)
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have h2 : ∀ᵐ ω ∂μ, ω ∈ limsup (fun k => ⋂ i ∈ J k, F i) atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hEm)).2 (measure_limsup_eq_one hEm hEind hsum)
  filter_upwards [h2] with ω hω
  rw [mem_limsup_iff_frequently_mem] at hω
  refine hst.frequently (hω.mono fun k hk i hi => ?_)
  simp only [Set.mem_iInter] at hk
  exact hk _ (Finset.mem_Ico.2 ⟨by omega, by omega⟩)

/-- **The constant matters.** The room above the level the gate holds is `H`, and in a failed round `t` exactly
`c / ln t` enters. If `c > H ln (1 / q)`, then almost surely outages that use up the whole room come infinitely often,
though the work falls to zero. With `log_decline_closes_gap`, the dividing constant is `H ln (1 / q)`; equality itself
is not settled here. -/
theorem log_decline_too_large (F : ℕ → Set Ω) (hF : ∀ i, MeasurableSet (F i)) (hind : iIndepSet F μ) (q c H : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hq : ∀ i, ENNReal.ofReal q ≤ μ (F i)) (hc : 0 < c)
    (hcH : H * Real.log (1 / q) < c) :
    ∀ᵐ ω ∂μ, ∃ᶠ t : ℕ in atTop, ∃ m : ℕ, (∀ i < m, ω ∈ F (t + i)) ∧
      H < ∑ i ∈ range m, c / Real.log ((t : ℝ) + i) := by
  have hL : 0 < Real.log (1 / q) := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  set L := Real.log (1 / q) with hLdef
  have hlog : Tendsto (fun t : ℕ => Real.log (t : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let n : ℕ → ℕ := fun t => ⌊Real.log (t : ℝ) / L⌋₊
  have hn1 : ∀ᶠ t in atTop, 1 ≤ n t := by
    filter_upwards [hlog.eventually_ge_atTop L] with t ht
    exact Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hL]; linarith)
  have hn : ∀ᶠ t : ℕ in atTop, (n t : ℝ) ≤ Real.log t / L := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact Nat.floor_le (div_nonneg (Real.log_nonneg (by exact_mod_cast ht)) hL.le)
  set K := Real.log (1 + 1 / L) with hK
  have hK0 : 0 ≤ K := Real.log_nonneg (by linarith [one_div_pos.2 hL])
  have hgap : 0 < c / L - H := by rw [sub_pos, lt_div_iff₀ hL]; exact hcH
  have hsum : ∀ᶠ t : ℕ in atTop, H < ∑ i ∈ range (n t), c / Real.log ((t : ℝ) + i) := by
    filter_upwards [hn, eventually_ge_atTop 2, hlog.eventually_gt_atTop ((c + H * K) / (c / L - H))]
      with t h1 h2 h3
    have ht : (1 : ℝ) < t := by exact_mod_cast h2
    have hu : 0 < Real.log (t : ℝ) := Real.log_pos ht
    have h4 : ∀ i ∈ range (n t), c / (Real.log t + K) ≤ c / Real.log ((t : ℝ) + i) := by
      intro i hi
      have h5 : (i : ℝ) ≤ Real.log t / L :=
        le_trans (by exact_mod_cast (mem_range.1 hi).le) h1
      have h6 : Real.log (t : ℝ) ≤ t := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h7 : Real.log t / L ≤ t / L := by gcongr
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h8 : (t : ℝ) + i ≤ t * (1 + 1 / L) := by
        have : (t : ℝ) * (1 + 1 / L) = t + t / L := by ring
        linarith
      have h9 : Real.log ((t : ℝ) + i) ≤ Real.log t + K := by
        rw [hK, ← Real.log_mul (by linarith) (by positivity)]
        exact Real.log_le_log (by linarith) h8
      exact div_le_div_of_nonneg_left hc.le (Real.log_pos (by linarith)) h9
    have h5 : Real.log t / L - 1 < n t := Nat.sub_one_lt_floor _
    have h6 : H * (Real.log t + K) < (Real.log t / L - 1) * c := by
      rw [div_lt_iff₀ hgap] at h3
      have : (Real.log t / L - 1) * c - H * (Real.log t + K)
          = Real.log t * (c / L - H) - (c + H * K) := by ring
      linarith
    calc H < (n t : ℝ) * (c / (Real.log t + K)) := by
          rw [mul_div_assoc', lt_div_iff₀ (by linarith)]
          exact h6.trans (mul_lt_mul_of_pos_right h5 hc)
      _ = ∑ _i ∈ range (n t), c / (Real.log t + K) := by simp
      _ ≤ _ := sum_le_sum h4
  filter_upwards [slow_headroom_fails F hF hind q hq0 hq1 hq n hn1 hn] with ω hω
  exact (hω.and_eventually hsum).mono fun t ht => ⟨n t, ht.1, ht.2⟩

end Veil.RecoveringII
