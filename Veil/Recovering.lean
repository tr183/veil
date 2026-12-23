/-
veil: release 55, harm that recovers: never or certain, the finite sum, uniform recovery, the level to hold, and work
that falls (Propositions 11.16 to 11.21). PROOFS, 22 December 2026.
The statements are those of statements/Recovering_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.Recovering: harm that recovers, when constant work can last and how much

Each round's work leaves something that fades with age. The questions are when a level that recovers stays at most a
threshold `x` forever, and how much work that allows. Version 5's numbers.

1. `never_or_certain` (Proposition 11.17(a) and (b)): with independent rounds of the same law, the level never passes
   `x`, almost surely, when the worst cases sum over the ages to at most `x`, and otherwise passes it for certain
   (`chance_ever_exceeds`: 0 or 1).
2. `random_recovery_iff` (Proposition 11.21): the same when the rate of recovery is itself random.
3. `average_bound` and its corollaries (Proposition 11.18): the long-run average work is at most `x / ∑ h`, attained by
   constant work; it is zero when the shares left do not sum to a finite number; with a residue the total work is
   bounded.
4. `bounded_iff_uniform` (Proposition 11.19): the level is bounded exactly when recovery is uniform over windows;
   `slow_return`: every dose returns to zero and the level grows without bound.
5. `level_to_hold` (Proposition 11.20): with recovery that depends on the level, constant work is held forever exactly
   when some level between the start and the threshold recovers it.
6. `price_of_constant_work`, `never_or_certain_mixture` (Proposition 11.17(c)): when the law is not known, the chance of
   ever passing `x` is the chance that the law is one of the bad ones.
7. `log_decline_necessary`, `log_decline_sufficient`, `log_decline_memoryless` (Proposition 11.16): with unbounded
   doses work must fall. Work that falls like one over the logarithm of time is enough when the doses have an
   exponential moment, and meets any tolerance (`log_schedule_any_tolerance`). For exponential doses it is the exact
   order: here when nothing carries over, and in `Veil.RecoveringIII.exact_order` when the level does.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace Veil.Recovering

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. Never or certain -/

/-- (helper) **Runs come back.** Independent events, one for each round, each of chance at least `p > 0`: almost
surely, for infinitely many `j`, all `n` events of the block of rounds `j n, …, j n + n − 1` occur. The blocks are
disjoint, so their events are independent of chance at least `p ^ n`, and the second Borel–Cantelli lemma applies. -/
theorem run_io (B : ℕ → Set Ω) (hB : ∀ s, MeasurableSet (B s)) (hind : iIndepSet B μ) (n : ℕ)
    (p : ℝ≥0∞) (hp : p ≠ 0) (hpB : ∀ s, p ≤ μ (B s)) :
    ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, ∀ i < n, ω ∈ B (j * n + i) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  set E : ℕ → Set Ω := fun j => ⋂ i ∈ (range n).image (fun i => j * n + i), B i with hE
  have hEm : ∀ j, MeasurableSet (E j) := fun j => Finset.measurableSet_biInter _ fun i _ => hB i
  have hEμ : ∀ j, μ (E j) = ∏ i ∈ (range n).image (fun i => j * n + i), μ (B i) := fun j =>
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
    have hn : 0 < n := by omega
    have h1 : (j * n + i) / n = j := by
      rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hi, add_zero]
    have h2 : (k * n + i') / n = k := by
      rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hi', add_zero]
    rw [← h1, ← h2, h]
  have hEind : iIndepSet E μ := by
    rw [iIndepSet_iff_meas_biInter hEm]
    intro J
    have h1 : ⋂ j ∈ J, E j = ⋂ i ∈ J.biUnion (fun j => (range n).image (fun i => j * n + i)), B i := by
      rw [Finset.set_biInter_biUnion]
    rw [h1, hind.meas_biInter, Finset.prod_biUnion fun j _ k _ hjk => hdisj j k hjk]
    exact prod_congr rfl fun j _ => (hEμ j).symm
  have hlow : ∀ j, p ^ n ≤ μ (E j) := by
    intro j
    rw [hEμ j, prod_image (by intro a _ b _ h; simpa using h)]
    calc p ^ n = ∏ _i ∈ range n, p := by simp
      _ ≤ ∏ i ∈ range n, μ (B (j * n + i)) := prod_le_prod fun i _ => hpB _
  have hsum : ∑' j, μ (E j) = ∞ := by
    refine top_unique ?_
    calc (∞ : ℝ≥0∞) = ∑' _j : ℕ, p ^ n := (ENNReal.tsum_const_eq_top_of_ne_zero (pow_ne_zero n hp)).symm
      _ ≤ ∑' j, μ (E j) := tsum_le_tsum hlow
  have h1 := measure_limsup_eq_one hEm hEind hsum
  have h2 : ∀ᵐ ω ∂μ, ω ∈ limsup E atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hEm)).2 h1
  filter_upwards [h2] with ω hω
  rw [mem_limsup_iff_frequently_mem] at hω
  refine hω.mono fun j hj i hi => ?_
  simp only [hE, Set.mem_iInter] at hj
  exact hj _ (mem_image_of_mem _ (mem_range.2 hi))

/-- (helper) If `x` is below a finite sum of ceilings `m k`, it is below the sum of some levels `c k`, each zero or
strictly below its ceiling. -/
theorem exists_lower_levels (m : ℕ → ℝ≥0∞) (n : ℕ) :
    ∀ x : ℝ≥0∞, x < ∑ k ∈ range n, m k →
      ∃ c : ℕ → ℝ≥0∞, (∀ k < n, c k = 0 ∨ c k < m k) ∧ x < ∑ k ∈ range n, c k := by
  induction n with
  | zero => intro x hx; simp at hx
  | succ n ih =>
    intro x hx
    rw [sum_range_succ] at hx
    have ext : ∀ (c : ℕ → ℝ≥0∞) (b : ℝ≥0∞), (∀ k < n, c k = 0 ∨ c k < m k) → (b = 0 ∨ b < m n) →
        x < ∑ k ∈ range n, c k + b →
        ∃ c : ℕ → ℝ≥0∞, (∀ k < n + 1, c k = 0 ∨ c k < m k) ∧ x < ∑ k ∈ range (n + 1), c k := by
      intro c b hc hb hx'
      refine ⟨Function.update c n b, fun k hk => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
        · rw [Function.update_of_ne h.ne]; exact hc k h
        · subst h; rw [Function.update_self]; exact hb
      · rw [sum_range_succ, Function.update_self]
        have : ∑ k ∈ range n, Function.update c n b k = ∑ k ∈ range n, c k :=
          sum_congr rfl fun k hk => Function.update_of_ne (mem_range.1 hk).ne _ _
        rw [this]; exact hx'
    by_cases h1 : ∑ k ∈ range n, m k = 0
    · rw [h1, zero_add] at hx
      obtain ⟨b, hb1, hb2⟩ := exists_between hx
      exact ext 0 b (fun k _ => Or.inl rfl) (Or.inr hb2) (by simpa using hb1)
    · by_cases h2 : m n = 0
      · rw [h2, add_zero] at hx
        obtain ⟨c, hc1, hc2⟩ := ih x hx
        exact ext c 0 hc1 (Or.inl rfl) (by simpa using hc2)
      · obtain ⟨y, hy, z, hz, hyz⟩ := ENNReal.exists_lt_add_of_lt_add hx h1 h2
        obtain ⟨c, hc1, hc2⟩ := ih y hy
        exact ext c z hc1 (Or.inr hz) (hyz.trans_le (add_le_add hc2.le le_rfl))

/-- The level after round `t`: `Y s k` is what round `s`'s work still contributes `k` rounds later, so the level is
`∑ k ≤ t, Y (t − k) k`. -/
noncomputable def carriedLevel (Y : ℕ → ℕ → Ω → ℝ≥0∞) (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ range (t + 1), Y (t - k) k ω

/-- (helper) The level is measurable. -/
theorem measurable_level (Y : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ s k, Measurable (Y s k)) (t : ℕ) :
    Measurable (carriedLevel Y t) := by
  exact Finset.measurable_sum _ fun k _ => hm (t - k) k

/-- **Never (Proposition 11.17(a)).** If the most each round's work can still contribute at each age, its essential
supremum, sums over all ages to at most `x`, then almost surely the level is at most `x` in every round. The rounds
need not be independent: only that each `Y s k` has the law of `Y 0 k`. -/
theorem never_exceeds (Y : ℕ → ℕ → Ω → ℝ≥0∞)
    (hid : ∀ s k, IdentDistrib (Y s k) (Y 0 k) μ μ) (x : ℝ≥0∞)
    (hx : ∑' k, essSup (Y 0 k) μ ≤ x) : ∀ᵐ ω ∂μ, ∀ t, carriedLevel Y t ω ≤ x := by
  have h1 : ∀ᵐ ω ∂μ, ∀ s k, Y s k ω ≤ essSup (Y 0 k) μ := by
    rw [ae_all_iff]; intro s
    rw [ae_all_iff]; intro k
    rw [← (hid s k).essSup_eq]
    exact ENNReal.ae_le_essSup _
  filter_upwards [h1] with ω hω t
  calc carriedLevel Y t ω ≤ ∑ k ∈ range (t + 1), essSup (Y 0 k) μ := sum_le_sum fun k _ => hω _ k
    _ ≤ ∑' k, essSup (Y 0 k) μ := sum_le_tsum _
    _ ≤ x := hx

/-- **Certain (Proposition 11.17(b)).** If the essential suprema sum over all ages to more than `x`, and the rounds are
independent with the same law, then almost surely the level passes `x`, and does so in infinitely many rounds. Within a
round, what is left at different ages may depend on each other in any way. -/
theorem certain_exceeds (Y : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ s k, Measurable (Y s k))
    (hind : iIndepFun (fun s ω k => Y s k ω) μ)
    (hid : ∀ s k, IdentDistrib (Y s k) (Y 0 k) μ μ) (x : ℝ≥0∞)
    (hx : x < ∑' k, essSup (Y 0 k) μ) : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < carriedLevel Y t ω := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  rw [ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hx
  obtain ⟨n, hn⟩ := hx
  obtain ⟨c, hc1, hc2⟩ := exists_lower_levels _ n x hn
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hn
    · exact h
  -- the event of round `s`: its work still contributes at least `c k` at the age `k` it is read at
  let D : ℕ → Set (ℕ → ℝ≥0∞) := fun s => {y | c (n - 1 - s % n) ≤ y (n - 1 - s % n)}
  let B : ℕ → Set Ω := fun s => (fun ω k => Y s k ω) ⁻¹' (D s)
  have hD : ∀ s, MeasurableSet (D s) := fun s =>
    measurableSet_le measurable_const (measurable_pi_apply _)
  have hB : ∀ s, MeasurableSet (B s) := fun s => (measurable_pi_iff.2 fun k => hm s k) (hD s)
  have hBind : iIndepSet B μ := by
    rw [iIndepSet_iff_meas_biInter hB]
    intro J
    exact hind.meas_biInter fun i _ => ⟨D i, hD i, rfl⟩
  have hpos : ∀ k < n, μ {ω | c k ≤ Y 0 k ω} ≠ 0 := by
    intro k hk h0
    rcases hc1 k hk with h | h
    · rw [h] at h0; simp at h0
    · refine absurd (essSup_le_of_ae_le (c k) ?_) (not_le.2 h)
      have h3 : ∀ᵐ ω ∂μ, ¬ c k ≤ Y 0 k ω := by rw [ae_iff]; simpa using h0
      filter_upwards [h3] with ω hω
      exact (not_le.1 hω).le
  have hBμ : ∀ s, μ (B s) = μ {ω | c (n - 1 - s % n) ≤ Y 0 (n - 1 - s % n) ω} := fun s =>
    (hid s _).measure_mem_eq (s := Set.Ici (c (n - 1 - s % n))) measurableSet_Ici
  let p : ℝ≥0∞ := (range n).inf fun k => μ {ω | c k ≤ Y 0 k ω}
  have hp : p ≠ 0 := by
    have : 0 < p := by
      rw [Finset.lt_inf_iff (by simp)]
      exact fun k hk => pos_iff_ne_zero.2 (hpos k (mem_range.1 hk))
    exact this.ne'
  have hpB : ∀ s, p ≤ μ (B s) := by
    intro s
    rw [hBμ s]
    exact Finset.inf_le (f := fun k => μ {ω | c k ≤ Y 0 k ω}) (mem_range.2 (by omega))
  filter_upwards [run_io B hB hBind n p hp hpB] with ω hω
  have htend : Tendsto (fun j => j * n + (n - 1)) atTop atTop :=
    tendsto_atTop_mono (fun j => (Nat.le_mul_of_pos_right j hn0).trans (Nat.le_add_right _ _))
      tendsto_id
  refine htend.frequently (hω.mono fun j hj => ?_)
  refine hc2.trans_le ?_
  calc ∑ k ∈ range n, c k ≤ ∑ k ∈ range n, Y (j * n + (n - 1) - k) k ω := by
        refine sum_le_sum fun k hk => ?_
        have hk' := mem_range.1 hk
        have h1 := hj (n - 1 - k) (by omega)
        have h2 : (j * n + (n - 1 - k)) % n = n - 1 - k := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have h3 : n - 1 - (n - 1 - k) = k := by omega
        have h4 : j * n + (n - 1) - k = j * n + (n - 1 - k) := by omega
        simp only [B, D, Set.mem_preimage, Set.mem_ofPred_eq, h2, h3] at h1
        rw [h4]; exact h1
    _ ≤ carriedLevel Y (j * n + (n - 1)) ω :=
        sum_le_sum_of_subset (range_mono (by omega))

/-- **Never or certain (Proposition 11.17(a) and (b)).** The rounds' works are independent and have the same law; `Y s
k` is what round `s`'s work still contributes `k` rounds later, and `m k = essSup (Y 0 k)` is the most it can be. If `∑
m k ≤ x`, almost surely the level never passes `x`. If `∑ m k > x`, almost surely it passes `x` in infinitely many
rounds. There is no case between: constant work that nothing refuses is safe forever or fails for certain, and which of
the two depends only on the worst cases at each age, added up over the ages, and not on their chances. -/
theorem never_or_certain (Y : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ s k, Measurable (Y s k))
    (hind : iIndepFun (fun s ω k => Y s k ω) μ)
    (hid : ∀ s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) μ μ) (x : ℝ≥0∞) :
    (∑' k, essSup (Y 0 k) μ ≤ x → ∀ᵐ ω ∂μ, ∀ t, carriedLevel Y t ω ≤ x) ∧
    (x < ∑' k, essSup (Y 0 k) μ → ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < carriedLevel Y t ω) := by
  have hid' : ∀ s k, IdentDistrib (Y s k) (Y 0 k) μ μ := fun s k =>
    (hid s).comp (measurable_pi_apply k)
  exact ⟨never_exceeds Y hid' x, certain_exceeds Y hm hind hid' x⟩

open Classical in
/-- **The chance of ever passing the threshold is 0 or 1**: it is 1 when the worst cases sum to more than `x`, and 0
otherwise. -/
theorem chance_ever_exceeds (Y : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ s k, Measurable (Y s k))
    (hind : iIndepFun (fun s ω k => Y s k ω) μ)
    (hid : ∀ s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) μ μ) (x : ℝ≥0∞) :
    μ {ω | ∃ t, x < carriedLevel Y t ω} = if x < ∑' k, essSup (Y 0 k) μ then 1 else 0 := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := never_or_certain Y hm hind hid x
  split_ifs with h
  · have h3 : ∀ᵐ ω ∂μ, ω ∈ {ω | ∃ t, x < carriedLevel Y t ω} := by
      filter_upwards [h2 h] with ω hω using hω.exists
    have hA : MeasurableSet {ω | ∃ t, x < carriedLevel Y t ω} := by
      rw [Set.ofPred_exists]
      exact MeasurableSet.iUnion fun t =>
        measurableSet_lt measurable_const (measurable_level Y hm t)
    exact (mem_ae_iff_prob_eq_one hA).1 h3
  · have h3 := h1 (not_lt.1 h)
    rw [ae_iff] at h3
    simpa using h3

/-! ### 2. Random recovery -/

/-- **Never, with random recovery.** Each round a share `R t` of the level goes and `W t` is added, the pairs having
the same law. If almost surely a round's work is at most what recovery takes from the threshold, `W ≤ R · x`, then
almost surely the level is at most `x` forever. This half needs no independence, and no sign of `R`, `W` or `x`. -/
theorem random_recovery_never (R W : ℕ → Ω → ℝ) (X : ℕ → Ω → ℝ) (x x0 : ℝ)
    (hid : ∀ t, IdentDistrib (fun ω => (R t ω, W t ω)) (fun ω => (R 0 ω, W 0 ω)) μ μ)
    (hR : ∀ᵐ ω ∂μ, R 0 ω ≤ 1) (hx0 : x0 ≤ x) (hX0 : ∀ ω, X 0 ω = x0)
    (hX : ∀ t ω, X (t + 1) ω = (1 - R t ω) * X t ω + W t ω)
    (hle : ∀ᵐ ω ∂μ, W 0 ω ≤ R 0 ω * x) : ∀ᵐ ω ∂μ, ∀ t, X t ω ≤ x := by
  have h1 : ∀ᵐ ω ∂μ, ∀ t, R t ω ≤ 1 ∧ W t ω ≤ R t ω * x := by
    rw [ae_all_iff]
    intro t
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 1 ∧ p.2 ≤ p.1 * x} :=
      (measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le measurable_snd (measurable_fst.mul_const x))
    exact (hid t).symm.ae_snd (p := fun p : ℝ × ℝ => p.1 ≤ 1 ∧ p.2 ≤ p.1 * x) hs (hR.and hle)
  filter_upwards [h1] with ω hω t
  induction t with
  | zero => rw [hX0]; exact hx0
  | succ t ih =>
    rw [hX t ω]
    nlinarith [hω t, mul_le_mul_of_nonneg_left ih (sub_nonneg.2 (hω t).1)]

/-- **Certain, with random recovery.** If the pairs are independent with the same law, `0 ≤ R ≤ 1`, `0 ≤ W`, and
`W ≤ R · x` fails with positive chance, then almost surely the level passes `x` in infinitely many rounds, from any
nonnegative start. -/
theorem random_recovery_certain (R W : ℕ → Ω → ℝ) (X : ℕ → Ω → ℝ) (x x0 : ℝ)
    (hRm : ∀ t, Measurable (R t)) (hWm : ∀ t, Measurable (W t))
    (hind : iIndepFun (fun t ω => (R t ω, W t ω)) μ)
    (hid : ∀ t, IdentDistrib (fun ω => (R t ω, W t ω)) (fun ω => (R 0 ω, W 0 ω)) μ μ)
    (hR : ∀ᵐ ω ∂μ, 0 ≤ R 0 ω ∧ R 0 ω ≤ 1) (hW : ∀ᵐ ω ∂μ, 0 ≤ W 0 ω)
    (hx0 : 0 ≤ x0) (hX0 : ∀ ω, X 0 ω = x0)
    (hX : ∀ t ω, X (t + 1) ω = (1 - R t ω) * X t ω + W t ω)
    (hnot : ¬ ∀ᵐ ω ∂μ, W 0 ω ≤ R 0 ω * x) : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  -- a positive margin met with positive chance
  obtain ⟨η, hη, hηpos⟩ : ∃ η : ℝ, 0 < η ∧ μ {ω | R 0 ω * x + η ≤ W 0 ω} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hnot
    have h1 : ∀ᵐ ω ∂μ, ∀ n : ℕ, ¬ R 0 ω * x + 1 / ((n : ℝ) + 1) ≤ W 0 ω := by
      rw [ae_all_iff]
      intro n
      have h2 := hcon (1 / ((n : ℝ) + 1)) (by positivity)
      rw [ae_iff]
      simpa only [not_not] using h2
    filter_upwards [h1] with ω hω
    by_contra h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 h))
    exact hω n (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (x / η)
  rw [div_lt_iff₀ hη] at hN
  let D : Set (ℝ × ℝ) := {p | p.1 * x + η ≤ p.2}
  have hD : MeasurableSet D :=
    measurableSet_le ((measurable_fst.mul_const x).add_const η) measurable_snd
  let B : ℕ → Set Ω := fun t => (fun ω => (R t ω, W t ω)) ⁻¹' D
  have hB : ∀ t, MeasurableSet (B t) := fun t => ((hRm t).prodMk (hWm t)) hD
  have hBind : iIndepSet B μ := by
    rw [iIndepSet_iff_meas_biInter hB]
    intro J
    exact hind.meas_biInter fun i _ => ⟨D, hD, rfl⟩
  have hBμ : ∀ t, μ (B t) = μ {ω | R 0 ω * x + η ≤ W 0 ω} := fun t => (hid t).measure_mem_eq hD
  have hgood : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ R t ω ∧ R t ω ≤ 1 ∧ 0 ≤ W t ω := by
    rw [ae_all_iff]
    intro t
    have hs : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2} :=
      (measurableSet_le measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_le measurable_const measurable_snd))
    refine (hid t).symm.ae_snd (p := fun p : ℝ × ℝ => 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2) hs ?_
    filter_upwards [hR, hW] with ω h1 h2 using ⟨h1.1, h1.2, h2⟩
  filter_upwards [run_io B hB hBind N _ hηpos (fun t => (hBμ t).ge), hgood] with ω hω hg
  have hnn : ∀ t, 0 ≤ X t ω := by
    intro t
    induction t with
    | zero => rw [hX0]; exact hx0
    | succ t ih =>
      rw [hX t ω]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 (hg t).2.1) ih) (hg t).2.2
  -- in a run of `N` such rounds the level passes `x`
  have hrun : ∀ j, (∀ i < N, ω ∈ B (j * N + i)) → ∃ i ≤ N, x < X (j * N + i) ω := by
    intro j hj
    by_contra hcon
    push Not at hcon
    have hrise : ∀ i ≤ N, (i : ℝ) * η ≤ X (j * N + i) ω := by
      intro i
      induction i with
      | zero => intro _; simpa using hnn (j * N)
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 : R (j * N + i) ω * x + η ≤ W (j * N + i) ω := hj i (by omega)
        have h3 := hcon i (by omega)
        have h4 := mul_nonneg (hg (j * N + i)).1 (sub_nonneg.2 h3)
        rw [← add_assoc, hX (j * N + i) ω]
        push_cast
        nlinarith
    linarith [hrise N le_rfl, hcon N le_rfl]
  rw [Filter.frequently_atTop] at hω ⊢
  intro a
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    refine ⟨a, le_rfl, ?_⟩
    have : x < 0 := by simpa using hN
    exact this.trans_le (hnn a)
  · obtain ⟨j, hj1, hj2⟩ := hω a
    obtain ⟨i, _, hi2⟩ := hrun j hj2
    exact ⟨j * N + i, by nlinarith [Nat.le_mul_of_pos_right j hpos], hi2⟩

/-- **Random recovery: never or certain (Proposition 11.21).** Independent pairs `(R t, W t)` with the same law, `0 ≤ R
≤ 1`, `0 ≤ W`, start `x0 ∈ [0, x]`, and `X (t + 1) = (1 − R t) · X t + W t`. If `W ≤ R · x` almost surely, the level is
at most `x` forever, almost surely; otherwise it passes `x` in infinitely many rounds, almost surely. So it stays below
forever exactly when no round, whatever its luck, adds more than its recovery takes from the threshold. -/
theorem random_recovery_iff (R W : ℕ → Ω → ℝ) (X : ℕ → Ω → ℝ) (x x0 : ℝ)
    (hRm : ∀ t, Measurable (R t)) (hWm : ∀ t, Measurable (W t))
    (hind : iIndepFun (fun t ω => (R t ω, W t ω)) μ)
    (hid : ∀ t, IdentDistrib (fun ω => (R t ω, W t ω)) (fun ω => (R 0 ω, W 0 ω)) μ μ)
    (hR : ∀ᵐ ω ∂μ, 0 ≤ R 0 ω ∧ R 0 ω ≤ 1) (hW : ∀ᵐ ω ∂μ, 0 ≤ W 0 ω)
    (hx0 : 0 ≤ x0) (hx0x : x0 ≤ x) (hX0 : ∀ ω, X 0 ω = x0)
    (hX : ∀ t ω, X (t + 1) ω = (1 - R t ω) * X t ω + W t ω) :
    ((∀ᵐ ω ∂μ, W 0 ω ≤ R 0 ω * x) → ∀ᵐ ω ∂μ, ∀ t, X t ω ≤ x) ∧
    ((¬ ∀ᵐ ω ∂μ, W 0 ω ≤ R 0 ω * x) → ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω) ∧
    ((∀ᵐ ω ∂μ, ∀ t, X t ω ≤ x) ↔ ∀ᵐ ω ∂μ, W 0 ω ≤ R 0 ω * x) := by
  have h1 := random_recovery_never R W X x x0 hid (hR.mono fun _ h => h.2) hx0x hX0 hX
  have h2 := random_recovery_certain R W X x x0 hRm hWm hind hid hR hW hx0 hX0 hX
  refine ⟨h1, h2, fun h => ?_, h1⟩
  by_contra hcon
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  obtain ⟨ω, hω1, hω2⟩ := (h.and (h2 hcon)).exists
  obtain ⟨t, ht⟩ := hω2.exists
  exact absurd (hω1 t) (not_le.2 ht)

/-! ### 3. The average work a level allows -/

/-- **The average bound (Proposition 11.18).** `h k` is the share of a round's work left `k` rounds later, `w s ≥ 0`
the work of round `s`, and the level `∑ s ≤ t, h (t − s) · w s` is at most `x` after every round. Then the sum of the
shares over ages `0, …, m` times the work of the first `T − m` rounds is at most `T · x`. -/
theorem average_bound (h w : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hw : ∀ s, 0 ≤ w s)
    (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) (m T : ℕ) :
    (∑ k ∈ range (m + 1), h k) * (∑ s ∈ range (T - m), w s) ≤ T * x := by
  have h1 : ∑ t ∈ range T, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ T * x := by
    calc ∑ t ∈ range T, ∑ s ∈ range (t + 1), h (t - s) * w s
        ≤ ∑ _t ∈ range T, x := sum_le_sum fun t _ => hx t
      _ = T * x := by simp
  refine le_trans ?_ h1
  have h2 : ∑ t ∈ range T, ∑ s ∈ range (t + 1), h (t - s) * w s
      = ∑ s ∈ range T, ∑ k ∈ range (T - s), h k * w s := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1 - p.2⟩) (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨t, s⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
    · rintro ⟨s, k⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
    · rintro ⟨t, s⟩ hp
      simp only [mem_sigma, mem_range] at hp
      have : s + (t - s) = t := by omega
      simp [this]
    · rintro ⟨s, k⟩ hp; simp
    · rintro ⟨t, s⟩ hp; rfl
  rw [h2, Finset.sum_mul_sum, Finset.sum_comm]
  calc ∑ s ∈ range (T - m), ∑ k ∈ range (m + 1), h k * w s
      ≤ ∑ s ∈ range (T - m), ∑ k ∈ range (T - s), h k * w s := by
        refine sum_le_sum fun s hs => ?_
        refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => mul_nonneg (hh k) (hw s)
        intro k hk
        simp only [mem_range] at hs hk ⊢; omega
    _ ≤ ∑ s ∈ range T, ∑ k ∈ range (T - s), h k * w s := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ =>
          sum_nonneg fun k _ => mul_nonneg (hh k) (hw s)
        intro s hs
        simp only [mem_range] at hs ⊢; omega

/-- (helper) The threshold of a constraint that is met is nonnegative. -/
theorem threshold_nonneg (h w : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hw : ∀ s, 0 ≤ w s)
    (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) : 0 ≤ x := by
  exact le_trans (sum_nonneg fun s _ => mul_nonneg (hh _) (hw s)) (hx 0)

/-- **A residue bounds the total work (Proposition 11.18(a)).** If at least a share `c > 0` of every round's work is
never recovered, then all the work ever done is at most `x / c`. -/
theorem total_work_le_of_residue (h w : ℕ → ℝ) (x c : ℝ) (hc : 0 < c) (hh : ∀ k, c ≤ h k)
    (hw : ∀ s, 0 ≤ w s) (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) (T : ℕ) :
    ∑ s ∈ range T, w s ≤ x / c := by
  have h1 : ∑ s ∈ range (T + 1), w s ≤ x / c := by
    rw [le_div_iff₀ hc, Finset.sum_mul]
    refine le_trans (sum_le_sum fun s _ => ?_) (hx T)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hh _) (hw s)
  exact le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ T)) fun s _ _ => hw s) h1

/-- (helper) The average work over `T` rounds is at most `(1 + m / T) · x / ∑ k ≤ m, h k`. -/
theorem average_le (h w : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hw : ∀ s, 0 ≤ w s)
    (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) (m T : ℕ)
    (hm : 0 < ∑ k ∈ range (m + 1), h k) (hT : 0 < T) :
    (∑ s ∈ range T, w s) / T ≤ (1 + m / T) * (x / ∑ k ∈ range (m + 1), h k) := by
  have h1 := average_bound h w x hh hw hx m (T + m)
  rw [Nat.add_sub_cancel] at h1
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h2 : (1 + (m : ℝ) / T) * (x / ∑ k ∈ range (m + 1), h k)
      = ((T + m : ℕ) * x / ∑ k ∈ range (m + 1), h k) / T := by
    push_cast; field_simp
  rw [h2]
  refine div_le_div_of_nonneg_right ?_ hT'.le
  rw [le_div_iff₀ hm, mul_comm]
  exact h1

/-- (helper) The average work is in the end at most any number above `x / ∑ k ≤ m, h k`. -/
theorem eventually_average_le (h w : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hw : ∀ s, 0 ≤ w s)
    (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) (m : ℕ)
    (hm : 0 < ∑ k ∈ range (m + 1), h k) (b : ℝ) (hb : x / ∑ k ∈ range (m + 1), h k < b) :
    ∀ᶠ T : ℕ in atTop, (∑ s ∈ range T, w s) / T ≤ b := by
  have h1 : Tendsto (fun T : ℕ => (1 + (m : ℝ) / T) * (x / ∑ k ∈ range (m + 1), h k)) atTop
      (𝓝 ((1 + 0) * (x / ∑ k ∈ range (m + 1), h k))) :=
    ((tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)).const_add 1).mul_const _
  rw [add_zero, one_mul] at h1
  filter_upwards [h1.eventually (gt_mem_nhds hb), eventually_gt_atTop 0] with T hT hT0
  exact le_trans (average_le h w x hh hw hx m T hm hT0) hT.le

/-- **No finite sum, no lasting work (Proposition 11.18(b)).** If the shares left do not sum to a finite number, then
under any rule that keeps the level at most `x` the average work per round goes to zero, even if every single dose is
recovered in full in the end. -/
theorem average_tendsto_zero (h w : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hw : ∀ s, 0 ≤ w s)
    (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) (hns : ¬ Summable h) :
    Tendsto (fun T : ℕ => (∑ s ∈ range T, w s) / T) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => ∑ k ∈ range (m + 1), h k) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg hh).1 hns).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m : ℕ => x / ∑ k ∈ range (m + 1), h k) atTop (𝓝 0) :=
    h1.const_div_atTop x
  have hnn : ∀ T : ℕ, 0 ≤ (∑ s ∈ range T, w s) / T := fun T =>
    div_nonneg (sum_nonneg fun s _ => hw s) (Nat.cast_nonneg T)
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun T => lt_of_lt_of_le ha (hnn T)
  · intro b hb
    obtain ⟨m, hm1, hm2⟩ :=
      ((h2.eventually (gt_mem_nhds (half_pos hb))).and (h1.eventually_gt_atTop 0)).exists
    filter_upwards [eventually_average_le h w x hh hw hx m hm2 (b / 2) hm1] with T hT
    linarith

/-- **The long-run average work (Proposition 11.18(c)).** If the shares left sum to `H > 0`, then under any rule that
keeps the level at most `x` the average work per round is in the end at most any number above `x / H`, and its limit
superior is at most `x / H`. -/
theorem average_limsup_le (h w : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hw : ∀ s, 0 ≤ w s)
    (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) (hs : Summable h)
    (hH : 0 < ∑' k, h k) :
    (∀ b, x / (∑' k, h k) < b → ∀ᶠ T : ℕ in atTop, (∑ s ∈ range T, w s) / T ≤ b) ∧
    limsup (fun T : ℕ => (∑ s ∈ range T, w s) / T) atTop ≤ x / ∑' k, h k := by
  have key : ∀ b, x / (∑' k, h k) < b → ∀ᶠ T : ℕ in atTop, (∑ s ∈ range T, w s) / T ≤ b := by
    intro b hb
    have h1 : Tendsto (fun m : ℕ => ∑ k ∈ range (m + 1), h k) atTop (𝓝 (∑' k, h k)) :=
      hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun m : ℕ => x / ∑ k ∈ range (m + 1), h k) atTop (𝓝 (x / ∑' k, h k)) :=
      tendsto_const_nhds.div h1 hH.ne'
    obtain ⟨m, hm1, hm2⟩ :=
      ((h2.eventually (gt_mem_nhds hb)).and (h1.eventually (lt_mem_nhds hH))).exists
    exact eventually_average_le h w x hh hw hx m hm2 b hm1
  refine ⟨key, le_of_forall_gt_imp_ge_of_dense fun b hb => ?_⟩
  refine limsup_le_of_le ?_ (key b hb)
  exact IsCoboundedUnder.of_frequently_ge (a := 0) (Frequently.of_forall fun T =>
    div_nonneg (sum_nonneg fun s _ => hw s) (Nat.cast_nonneg T))

/-- **Constant work attains the bound (Proposition 11.18(c)).** The constant work `x / H` keeps the level at most `x`
after every round, and its average is `x / H`: the bound of `average_limsup_le` is the best. -/
theorem constant_work_attains (h : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hx0 : 0 ≤ x)
    (hs : Summable h) (hH : 0 < ∑' k, h k) :
    (∀ t : ℕ, ∑ s ∈ range (t + 1), h (t - s) * (x / ∑' k, h k) ≤ x) ∧
    ∀ T : ℕ, 0 < T → (∑ _s ∈ range T, x / ∑' k, h k) / T = x / ∑' k, h k := by
  constructor
  · intro t
    rw [← Finset.sum_mul]
    have h1 : ∑ s ∈ range (t + 1), h (t - s) = ∑ k ∈ range (t + 1), h k := by
      have := Finset.sum_range_reflect h (t + 1)
      simpa using this
    rw [h1]
    calc (∑ k ∈ range (t + 1), h k) * (x / ∑' k, h k)
        ≤ (∑' k, h k) * (x / ∑' k, h k) :=
          mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ fun k _ => hh k) (div_nonneg hx0 hH.le)
      _ = x := by field_simp
  · intro T hT
    have : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp

/-! ### 4. Bounded levels and uniform recovery -/

/-- (helper) The level is at least one round's dose. -/
theorem one_le_level (a S : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (hS0 : S 0 = 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) : ∀ t, 1 ≤ S t := by
  intro t
  induction t with
  | zero => exact hS0.ge
  | succ t ih =>
    rw [hS t]
    have := mul_nonneg (ha0 (t + 1)) (zero_le_one.trans ih)
    linarith

/-- The recursion is the level of unit work: `S t = ∑ s ≤ t, ∏ (s < j ≤ t), a j`, where the product is the share of
round `s`'s dose left after round `t`. -/
theorem level_eq_sum (a S : ℕ → ℝ) (hS0 : S 0 = 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) :
    ∀ t, S t = ∑ s ∈ range (t + 1), ∏ j ∈ Ioc s t, a j := by
  intro t
  induction t with
  | zero => simp [hS0]
  | succ t ih =>
    rw [sum_range_succ, hS t, ih, Ioc_self, prod_empty, add_comm, mul_sum]
    congr 1
    refine sum_congr rfl fun s hs => ?_
    have hst : s ≤ t := by simpa [Nat.lt_succ_iff] using hs
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hst, prod_insert (by simp)]

/-- (helper) If the level is at most `G`, the share left after any `n` rounds is at most `G · (1 − 1 / G) ^ n`. -/
theorem window_le_geometric (a S : ℕ → ℝ) (G : ℝ) (ha0 : ∀ j, 0 ≤ a j) (hS0 : S 0 = 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) (hG : ∀ t, S t ≤ G) (s n : ℕ) :
    ∏ j ∈ range n, a (s + 1 + j) ≤ G * (1 - 1 / G) ^ n := by
  have h1 := one_le_level a S ha0 hS0 hS
  have hG1 : 1 ≤ G := (h1 0).trans (hG 0)
  have hGpos : 0 < G := by linarith
  have hr0 : 0 ≤ 1 - 1 / G := by
    rw [sub_nonneg, div_le_one hGpos]; exact hG1
  have key : ∀ n, (∏ j ∈ range n, a (s + 1 + j)) * S s ≤ (1 - 1 / G) ^ n * S (s + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e1 : a (s + 1 + n) * S (s + n) = S (s + (n + 1)) - 1 := by
        have := hS (s + n)
        rw [show s + (n + 1) = s + n + 1 by ring, this, show s + 1 + n = s + n + 1 by ring]; ring
      have e2 : S (s + (n + 1)) - 1 ≤ (1 - 1 / G) * S (s + (n + 1)) := by
        have : S (s + (n + 1)) / G ≤ 1 := (div_le_one hGpos).2 (hG _)
        have e3 : (1 - 1 / G) * S (s + (n + 1)) = S (s + (n + 1)) - S (s + (n + 1)) / G := by ring
        rw [e3]; linarith
      calc (∏ j ∈ range (n + 1), a (s + 1 + j)) * S s
          = a (s + 1 + n) * ((∏ j ∈ range n, a (s + 1 + j)) * S s) := by
            rw [prod_range_succ]; ring
        _ ≤ a (s + 1 + n) * ((1 - 1 / G) ^ n * S (s + n)) :=
            mul_le_mul_of_nonneg_left ih (ha0 _)
        _ = (1 - 1 / G) ^ n * (a (s + 1 + n) * S (s + n)) := by ring
        _ ≤ (1 - 1 / G) ^ n * ((1 - 1 / G) * S (s + (n + 1))) := by
            rw [e1]; exact mul_le_mul_of_nonneg_left e2 (pow_nonneg hr0 n)
        _ = (1 - 1 / G) ^ (n + 1) * S (s + (n + 1)) := by ring
  have hP : 0 ≤ ∏ j ∈ range n, a (s + 1 + j) := prod_nonneg fun j _ => ha0 _
  calc ∏ j ∈ range n, a (s + 1 + j)
      ≤ (∏ j ∈ range n, a (s + 1 + j)) * S s := le_mul_of_one_le_right hP (h1 s)
    _ ≤ (1 - 1 / G) ^ n * S (s + n) := key n
    _ ≤ (1 - 1 / G) ^ n * G := mul_le_mul_of_nonneg_left (hG _) (pow_nonneg hr0 n)
    _ = G * (1 - 1 / G) ^ n := by ring

/-- (helper) The level `n` rounds later is at most `n` new doses and the share left of the level now. -/
theorem level_window (a S : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) (t n : ℕ) :
    S (t + n) ≤ n + (∏ j ∈ range n, a (t + 1 + j)) * S t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show t + (n + 1) = t + n + 1 by ring, hS (t + n), prod_range_succ,
      show t + n + 1 = t + 1 + n by ring]
    have h1 := mul_le_mul_of_nonneg_left ih (ha0 (t + 1 + n))
    have h2 : a (t + 1 + n) * n ≤ 1 * n := mul_le_mul_of_nonneg_right (ha1 _) (Nat.cast_nonneg n)
    push_cast
    nlinarith [h1, h2]

/-- **Uniform recovery bounds the level (Proposition 11.19).** If over every window of `N` rounds at most a share `q <
1` is left, the level of unit work is at most `N / (1 − q)` forever. -/
theorem level_le_of_uniform (a S : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hS0 : S 0 = 1) (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) (N : ℕ) (hN : 1 ≤ N) (q : ℝ)
    (hq : q < 1) (hw : ∀ s, ∏ j ∈ range N, a (s + 1 + j) ≤ q) :
    ∀ t, S t ≤ N / (1 - q) := by
  have hq0 : 0 ≤ q := le_trans (prod_nonneg fun j _ => ha0 _) (hw 0)
  have hq' : 0 < 1 - q := by linarith
  have h1 := one_le_level a S ha0 hS0 hS
  have hsmall : ∀ t : ℕ, S t ≤ t + 1 := by
    intro t
    induction t with
    | zero => simp [hS0]
    | succ t ih =>
      rw [hS t]
      have := mul_le_mul_of_nonneg_right (ha1 (t + 1)) (zero_le_one.trans (h1 t))
      push_cast; linarith
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases lt_or_ge t N with h | h
    · have h2 : (t : ℝ) + 1 ≤ N := by exact_mod_cast h
      refine ((hsmall t).trans h2).trans ?_
      rw [le_div_iff₀ hq']
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    · have h3 := ih (t - N) (by omega)
      have h4 := level_window a S ha0 ha1 hS (t - N) N
      rw [Nat.sub_add_cancel h] at h4
      have h5 : (∏ j ∈ range N, a (t - N + 1 + j)) * S (t - N) ≤ q * (N / (1 - q)) :=
        mul_le_mul (hw _) h3 (zero_le_one.trans (h1 _)) hq0
      have h6 : (N : ℝ) + q * (N / (1 - q)) = N / (1 - q) := by field_simp; ring
      linarith

/-- **The level is bounded exactly when recovery is uniform (Proposition 11.19).** Round `j` leaves a share `a j ∈ [0,
1]` of the level and adds one dose. The level is bounded forever if and only if there are a length `N ≥ 1` and a share
`q < 1` such that every window of `N` consecutive rounds leaves at most `q`. -/
theorem bounded_iff_uniform (a S : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hS0 : S 0 = 1) (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) :
    BddAbove (Set.range S) ↔
      ∃ N : ℕ, 1 ≤ N ∧ ∃ q : ℝ, q < 1 ∧ ∀ s, ∏ j ∈ range N, a (s + j) ≤ q := by
  have ha0 : ∀ j, 0 ≤ a j := fun j => (ha j).1
  constructor
  · rintro ⟨G, hG⟩
    have hG' : ∀ t, S t ≤ G := fun t => hG ⟨t, rfl⟩
    have hG1 : 1 ≤ G := (one_le_level a S ha0 hS0 hS 0).trans (hG' 0)
    have hGpos : 0 < G := by linarith
    have hr0 : 0 ≤ 1 - 1 / G := by rw [sub_nonneg, div_le_one hGpos]; exact hG1
    have hr1 : 1 - 1 / G < 1 := by
      have : 0 < 1 / G := by positivity
      linarith
    have hlim : Tendsto (fun n : ℕ => G * (1 - 1 / G) ^ n) atTop (𝓝 (G * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul G
    rw [mul_zero] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    refine ⟨n + 1, by omega, 1 / 2, by norm_num, fun s => ?_⟩
    have h1 : ∏ j ∈ range (n + 1), a (s + j) = (∏ j ∈ range n, a (s + 1 + j)) * a s := by
      rw [prod_range_succ']
      simp [add_assoc, add_comm 1]
    rw [h1]
    have h2 := window_le_geometric a S G ha0 hS0 hS hG' s n
    have h3 : 0 ≤ ∏ j ∈ range n, a (s + 1 + j) := prod_nonneg fun j _ => ha0 _
    nlinarith [(ha s).2, mul_le_of_le_one_right h3 (ha s).2]
  · rintro ⟨N, hN, q, hq, hw⟩
    refine ⟨N / (1 - q), ?_⟩
    rintro _ ⟨t, rfl⟩
    exact level_le_of_uniform a S ha0 (fun j => (ha j).2) hS0 hS N hN q hq (fun s => hw (s + 1)) t

/-- **Every dose returns to zero and the level still grows without bound (after Proposition 11.19).** With `a j = 1 − 1
/ (j + 1)`, every round recovers something, every single dose goes to zero, and the level of unit work is `(t + 2) /
2`. -/
theorem slow_return (a S : ℕ → ℝ) (haj : ∀ j : ℕ, a j = 1 - 1 / ((j : ℝ) + 1)) (hS0 : S 0 = 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) :
    (∀ j, 0 ≤ a j ∧ a j < 1) ∧
    (∀ s, Tendsto (fun n => ∏ j ∈ range n, a (s + 1 + j)) atTop (𝓝 0)) ∧
    (∀ t : ℕ, S t = ((t : ℝ) + 2) / 2) ∧ ¬ BddAbove (Set.range S) := by
  have hSt : ∀ t : ℕ, S t = ((t : ℝ) + 2) / 2 := by
    intro t
    induction t with
    | zero => simp [hS0]
    | succ t ih =>
      rw [hS t, ih, haj]
      push_cast
      have : (t : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
  refine ⟨fun j => ?_, fun s => ?_, hSt, ?_⟩
  · rw [haj]
    have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    constructor
    · rw [sub_nonneg, div_le_one h1]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    · have : 0 < 1 / ((j : ℝ) + 1) := by positivity
      linarith
  · have h1 : ∀ n : ℕ, ∏ j ∈ range n, a (s + 1 + j) = ((s : ℝ) + 1) / ((s : ℝ) + 1 + n) := by
      intro n
      induction n with
      | zero =>
        have : (s : ℝ) + 1 ≠ 0 := by positivity
        simp [this]
      | succ n ih =>
        rw [prod_range_succ, ih, haj]
        push_cast
        have : (s : ℝ) + 1 + n ≠ 0 := by positivity
        have : (s : ℝ) + 1 + n + 1 ≠ 0 := by positivity
        have : (s : ℝ) + 1 + (n + 1) ≠ 0 := by positivity
        field_simp
        ring
    simp_rw [h1]
    exact (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_div_atTop _
  · rintro ⟨G, hG⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * G)
    have h1 := hG ⟨n, rfl⟩
    rw [hSt n] at h1
    linarith

/-! ### 5. The level to hold -/

/-- **Constant work is held forever exactly when some level recovers it (Proposition 11.20).** At level `y` a round
recovers `r y`, with `0 ≤ r y ≤ y`, `r` continuous, and what is left, `y − r y`, not falling in `y`. From `x0 ∈ [0, x]`
with constant work `c ≥ 0`, the level stays at most `x` forever if and only if some level `y` between `x0` and `x`
recovers at least `c` in a round. The recursion is asked only while the level is at most `x`, so `r` outside `[0, x]`
does not matter. -/
theorem level_to_hold (r : ℝ → ℝ) (x x0 c : ℝ) (X : ℕ → ℝ)
    (hcont : ContinuousOn r (Set.Icc 0 x)) (hr : ∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y)
    (hmono : MonotoneOn (fun y => y - r y) (Set.Icc 0 x)) (hx0 : x0 ∈ Set.Icc 0 x)
    (hc : 0 ≤ c) (hX0 : X 0 = x0) (hX : ∀ t, X t ≤ x → X (t + 1) = X t - r (X t) + c) :
    (∀ t, X t ≤ x) ↔ ∃ y ∈ Set.Icc x0 x, c ≤ r y := by
  constructor
  · intro hall
    by_contra hcon
    push Not at hcon
    have hsub : Set.Icc x0 x ⊆ Set.Icc 0 x := Set.Icc_subset_Icc_left hx0.1
    obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hx0.2)
      (hcont.mono hsub)
    have hδ : 0 < c - r y := by linarith [hcon y hy]
    have hrise : ∀ t : ℕ, x0 + t * (c - r y) ≤ X t := by
      intro t
      induction t with
      | zero => simp [hX0]
      | succ t ih =>
        have hge : x0 ≤ X t := le_trans (by nlinarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]) ih
        have h1 : r (X t) ≤ r y := hmax ⟨hge, hall t⟩
        rw [hX t (hall t)]
        push_cast; linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((x - x0) / (c - r y))
    rw [div_lt_iff₀ hδ] at hn
    linarith [hrise n, hall n]
  · rintro ⟨y, hy, hcy⟩
    have hy0 : y ∈ Set.Icc 0 x := ⟨hx0.1.trans hy.1, hy.2⟩
    have key : ∀ t, 0 ≤ X t ∧ X t ≤ y := by
      intro t
      induction t with
      | zero => rw [hX0]; exact ⟨hx0.1, hy.1⟩
      | succ t ih =>
        have hm : X t ∈ Set.Icc 0 x := ⟨ih.1, ih.2.trans hy.2⟩
        rw [hX t hm.2]
        have h1 := hmono hm hy0 ih.2
        simp only at h1
        exact ⟨by linarith [(hr _ hm).2], by linarith⟩
    exact fun t => (key t).2.trans hy.2

/-- **The best constant work and the level to hold it at (Proposition 11.20).** There is a level `y` between `x0` and
`x` at which recovery is greatest, and a constant work `c` is held forever from `x0` exactly when `c ≤ r y`. -/
theorem best_constant_work (r : ℝ → ℝ) (x x0 : ℝ)
    (hcont : ContinuousOn r (Set.Icc 0 x)) (hr : ∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y)
    (hmono : MonotoneOn (fun y => y - r y) (Set.Icc 0 x)) (hx0 : x0 ∈ Set.Icc 0 x) :
    ∃ y ∈ Set.Icc x0 x, (∀ z ∈ Set.Icc x0 x, r z ≤ r y) ∧
      ∀ (c : ℝ) (X : ℕ → ℝ), 0 ≤ c → X 0 = x0 →
        (∀ t, X t ≤ x → X (t + 1) = X t - r (X t) + c) → ((∀ t, X t ≤ x) ↔ c ≤ r y) := by
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hx0.2)
    (hcont.mono (Set.Icc_subset_Icc_left hx0.1))
  refine ⟨y, hy, fun z hz => hmax hz, fun c X hc hX0 hX => ?_⟩
  rw [level_to_hold r x x0 c X hcont hr hmono hx0 hc hX0 hX]
  exact ⟨fun ⟨z, hz, hcz⟩ => hcz.trans (hmax hz), fun h => ⟨y, hy, h⟩⟩

/-! ### 6. The price of constant work -/

/-- **The price of constant work.** `Θ` is what is not known about the law. The premise `hcond` is the 0-or-1 law
itself: given `Θ`, the event `A` (the level ever passes the threshold) is certain when `Θ ∈ B` and impossible
otherwise. Then its chance is exactly the chance that `Θ ∈ B`. That constant work meets the premise is
`never_or_certain`; `never_or_certain_mixture` puts the two together. -/
theorem price_of_constant_work {E : Type*} [MeasurableSpace E] [IsFiniteMeasure μ] (Θ : Ω → E)
    (hΘ : Measurable Θ) (A : Set Ω) (hA : MeasurableSet A) (B : Set E) (hB : MeasurableSet B)
    (hcond : μ[A.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap Θ inferInstance]
      =ᵐ[μ] (Θ ⁻¹' B).indicator fun _ => 1) :
    μ A = μ (Θ ⁻¹' B) := by
  have h1 : ∫ ω, (μ[A.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap Θ inferInstance]) ω ∂μ
      = ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂μ := integral_condExp hΘ.comap_le
  rw [integral_congr_ae hcond, integral_indicator_const _ (hΘ hB), integral_indicator_const _ hA] at h1
  simp only [smul_eq_mul, mul_one] at h1
  exact ((measureReal_eq_measureReal_iff).1 h1).symm

/-- (helper) The essential supremum is a measurable function of the law. -/
theorem measurable_essSup_kernel {E : Type*} [MeasurableSpace E] (κ : Kernel E Ω)
    (f : Ω → ℝ≥0∞) (hf : Measurable f) : Measurable fun θ => essSup f (κ θ) := by
  refine measurable_of_Ioi fun a => ?_
  have h1 : (fun θ => essSup f (κ θ)) ⁻¹' Set.Ioi a = {θ | κ θ {ω | a < f ω} ≠ 0} := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq]
    rw [← not_iff_not, not_lt, not_not]
    constructor
    · intro h
      have : ∀ᵐ ω ∂κ θ, f ω ≤ a := (ENNReal.ae_le_essSup f).mono fun ω hω => hω.trans h
      rw [ae_iff] at this
      simpa using this
    · intro h
      refine essSup_le_of_ae_le a ?_
      have : ∀ᵐ ω ∂κ θ, f ω ≤ a := by rw [ae_iff]; simpa using h
      exact this
  rw [h1]
  exact (κ.measurable_coe (measurableSet_lt measurable_const hf)) (measurableSet_singleton 0).compl

/-- **Never or certain, when the law is not known (Proposition 11.17(c)).** `ν` is the distribution of the unknown `θ`,
and given `θ` the rounds are independent with the same law. Then the chance of ever passing `x` is exactly the
`ν`-chance that the worst cases of the true law sum to more than `x`. The mixture may be finite, countable or
continuous. -/
theorem never_or_certain_mixture {E : Type*} [MeasurableSpace E] (ν : Measure E) (κ : Kernel E Ω)
    (Y : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ s k, Measurable (Y s k))
    (hind : ∀ᵐ θ ∂ν, iIndepFun (fun s ω k => Y s k ω) (κ θ))
    (hid : ∀ᵐ θ ∂ν, ∀ s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) (κ θ) (κ θ))
    (x : ℝ≥0∞) :
    (ν.bind κ) {ω | ∃ t, x < carriedLevel Y t ω} = ν {θ | x < ∑' k, essSup (Y 0 k) (κ θ)} := by
  classical
  have hA : MeasurableSet {ω | ∃ t, x < carriedLevel Y t ω} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun t => measurableSet_lt measurable_const (measurable_level Y hm t)
  have hB : MeasurableSet {θ | x < ∑' k, essSup (Y 0 k) (κ θ)} :=
    measurableSet_lt measurable_const
      (Measurable.tsum fun k => measurable_essSup_kernel κ _ (hm 0 k))
  rw [Measure.bind_apply hA κ.measurable.aemeasurable, ← lintegral_indicator_one hB]
  refine lintegral_congr_ae ?_
  filter_upwards [hind, hid] with θ h1 h2
  rw [chance_ever_exceeds Y hm h1 h2 x, Set.indicator_apply]
  rfl

open Classical in
/-- **The same for finitely or countably many laws** `P i` with weights `p i`: the chance of ever passing `x` is the
total weight of the laws whose worst cases sum to more than `x`. -/
theorem never_or_certain_countable {ι : Type*} [Countable ι] (p : ι → ℝ≥0∞) (P : ι → Measure Ω)
    (Y : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ s k, Measurable (Y s k))
    (hind : ∀ i, iIndepFun (fun s ω k => Y s k ω) (P i))
    (hid : ∀ i s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) (P i) (P i))
    (x : ℝ≥0∞) :
    (Measure.sum fun i => p i • P i) {ω | ∃ t, x < carriedLevel Y t ω}
      = ∑' i, if x < ∑' k, essSup (Y 0 k) (P i) then p i else 0 := by
  have hA : MeasurableSet {ω | ∃ t, x < carriedLevel Y t ω} := by
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun t => measurableSet_lt measurable_const (measurable_level Y hm t)
  rw [Measure.sum_apply _ hA]
  refine tsum_congr fun i => ?_
  rw [smul_apply, chance_ever_exceeds Y hm (hind i) (hid i) x, smul_eq_mul]
  split_ifs <;> simp

/-! ### 7. Work that declines like one over the logarithm of time -/

/-- (helper) Independent doses `W t`, not necessarily of the same law, at works `w t`: if the chances that a single
round's dose alone passes `x` sum to infinity, the level passes `x` in infinitely many rounds, almost surely. -/
theorem exceeds_of_tsum_eq_top (w : ℕ → ℝ) (W X : ℕ → Ω → ℝ) (x : ℝ) (hw : ∀ t, 0 < w t)
    (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W μ)
    (hXW : ∀ t, ∀ᵐ ω ∂μ, w t * W t ω ≤ X t ω)
    (hsum : ∑' t, μ {ω | x / w t < W t ω} = ∞) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let A : ℕ → Set Ω := fun t => W t ⁻¹' Set.Ioi (x / w t)
  have hA : ∀ t, MeasurableSet (A t) := fun t => hWm t measurableSet_Ioi
  have hAind : iIndepSet A μ := by
    rw [iIndepSet_iff_meas_biInter hA]
    intro J
    exact hind.meas_biInter fun i _ => ⟨Set.Ioi (x / w i), measurableSet_Ioi, rfl⟩
  have h1 := measure_limsup_eq_one hA hAind hsum
  have h2 : ∀ᵐ ω ∂μ, ω ∈ limsup A atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hA)).2 h1
  filter_upwards [h2, ae_all_iff.2 hXW] with ω hω hX
  rw [mem_limsup_iff_frequently_mem] at hω
  refine hω.mono fun t ht => lt_of_lt_of_le ?_ (hX t)
  have h3 : x / w t < W t ω := ht
  rwa [div_lt_iff₀ (hw t), mul_comm] at h3

/-- **How fast work must fall (Proposition 11.16(b)).** The doses are independent with the same law, round `t` does
work `w t > 0`, and the level is at least the round's own dose, `w t · W t`. If the chances `P(W > x / w t)` sum to
infinity, then almost surely the level passes `x` in infinitely many rounds. -/
theorem log_decline_necessary (w : ℕ → ℝ) (W X : ℕ → Ω → ℝ) (x : ℝ) (hw : ∀ t, 0 < w t)
    (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W μ)
    (hid : ∀ t, IdentDistrib (W t) (W 0) μ μ)
    (hXW : ∀ t, ∀ᵐ ω ∂μ, w t * W t ω ≤ X t ω)
    (hsum : ∑' t, μ {ω | x / w t < W 0 ω} = ∞) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  refine exceeds_of_tsum_eq_top w W X x hw hWm hind hXW ?_
  rw [← hsum]
  exact tsum_congr fun t => (hid t).measure_mem_eq (s := Set.Ioi (x / w t)) measurableSet_Ioi

/-- (helper) If `U` has mean at most `C` on every event of the past, then `E[G · U] ≤ C · E[G]` for every nonnegative
`G` fixed by the past. -/
theorem lintegral_mul_le_of_past {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (hm : m ≤ mΩ) (U : Ω → ℝ≥0∞)
    (hU : Measurable U) (C : ℝ≥0∞)
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, U ω ∂μ ≤ C * μ A) (G : Ω → ℝ≥0∞)
    (hG : Measurable[m] G) : ∫⁻ ω, G ω * U ω ∂μ ≤ C * ∫⁻ ω, G ω ∂μ := by
  have h1 : (μ.withDensity U).trim hm ≤ (C • μ).trim hm := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm A hA)]
    simpa using h A hA
  calc ∫⁻ ω, G ω * U ω ∂μ = ∫⁻ ω, G ω ∂(μ.withDensity U) := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hU (hG.mono hm le_rfl)]
        exact lintegral_congr fun ω => by simp [mul_comm]
    _ = ∫⁻ ω, G ω ∂((μ.withDensity U).trim hm) := (lintegral_trim hm hG).symm
    _ ≤ ∫⁻ ω, G ω ∂((C • μ).trim hm) := lintegral_mono' h1 le_rfl
    _ = ∫⁻ ω, G ω ∂(C • μ) := lintegral_trim hm hG
    _ = C * ∫⁻ ω, G ω ∂μ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- (helper) The chord of the exponential: `exp (l y) ≤ φ ^ l · ((1 − l) + l · exp y / φ)` for `l ∈ [0, 1]`. -/
theorem exp_mul_le (φ l y : ℝ) (hφ : 1 ≤ φ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Real.exp (l * y) ≤ φ ^ l * (1 - l) + φ ^ l * (l / φ) * Real.exp y := by
  have hφ0 : 0 < φ := by linarith
  have h1 := convexOn_exp.2 (Set.mem_univ (y - Real.log φ)) (Set.mem_univ (0 : ℝ)) hl0
    (sub_nonneg.2 hl1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h1
  rw [Real.exp_sub, Real.exp_log hφ0] at h1
  have h2 : Real.exp (l * y) = φ ^ l * Real.exp (l * (y - Real.log φ)) := by
    rw [Real.rpow_def_of_pos hφ0, ← Real.exp_add]
    congr 1; ring
  rw [h2]
  calc φ ^ l * Real.exp (l * (y - Real.log φ)) ≤ φ ^ l * (l * (Real.exp y / φ) + (1 - l)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hφ0.le l)
    _ = φ ^ l * (1 - l) + φ ^ l * (l / φ) * Real.exp y := by ring

/-- (helper) If `E[exp (θ V) | past] ≤ φ` then for `l ∈ [0, 1]` and `G ≥ 0` fixed by the past,
`E[G · exp (l θ V)] ≤ φ ^ l · E[G]` (Jensen's inequality, conditionally). -/
theorem lintegral_tilt_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (V : Ω → ℝ) (hV : Measurable V) (θ φ l : ℝ) (hφ : 1 ≤ φ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hint : Integrable (fun ω => Real.exp (θ * V ω)) μ)
    (hcond : μ[fun ω => Real.exp (θ * V ω) | m] ≤ᵐ[μ] fun _ => φ) (G : Ω → ℝ≥0∞)
    (hG : Measurable[m] G) :
    ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (l * (θ * V ω))) ∂μ
      ≤ ENNReal.ofReal (φ ^ l) * ∫⁻ ω, G ω ∂μ := by
  have hφ0 : 0 < φ := by linarith
  have hVθ : Measurable fun ω => Real.exp (l * (θ * V ω)) :=
    ((hV.const_mul θ).const_mul l).exp
  refine lintegral_mul_le_of_past hm _ hVθ.ennreal_ofReal _ (fun A hA => ?_) G hG
  have hdom : Integrable (fun ω => φ ^ l * (1 - l) + φ ^ l * (l / φ) * Real.exp (θ * V ω)) μ :=
    (integrable_const _).add (hint.const_mul _)
  have hint' : Integrable (fun ω => Real.exp (l * (θ * V ω))) μ := by
    refine hdom.mono' hVθ.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact exp_mul_le φ l _ hφ hl0 hl1
  have h1 : ∫ ω in A, Real.exp (θ * V ω) ∂μ ≤ φ * μ.real A := by
    rw [← setIntegral_condExp hm hint hA]
    calc ∫ ω in A, (μ[fun ω => Real.exp (θ * V ω) | m]) ω ∂μ ≤ ∫ _ω in A, φ ∂μ :=
          setIntegral_mono_ae integrable_condExp.integrableOn (integrable_const _).integrableOn hcond
      _ = φ * μ.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 : ∫ ω in A, Real.exp (l * (θ * V ω)) ∂μ ≤ φ ^ l * μ.real A := by
    calc ∫ ω in A, Real.exp (l * (θ * V ω)) ∂μ
        ≤ ∫ ω in A, (φ ^ l * (1 - l) + φ ^ l * (l / φ) * Real.exp (θ * V ω)) ∂μ :=
          integral_mono hint'.integrableOn hdom.integrableOn fun ω =>
            exp_mul_le φ l _ hφ hl0 hl1
      _ = φ ^ l * (1 - l) * μ.real A + φ ^ l * (l / φ) * ∫ ω in A, Real.exp (θ * V ω) ∂μ := by
          rw [integral_add (integrable_const _).integrableOn (hint.const_mul _).integrableOn,
            setIntegral_const, smul_eq_mul, integral_const_mul, mul_comm (μ.real A)]
      _ ≤ φ ^ l * (1 - l) * μ.real A + φ ^ l * (l / φ) * (φ * μ.real A) := by
          have : 0 ≤ φ ^ l * (l / φ) := by positivity
          linarith [mul_le_mul_of_nonneg_left h1 this]
      _ = φ ^ l * μ.real A := by field_simp; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint'.integrableOn
    (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
  calc ENNReal.ofReal (∫ ω in A, Real.exp (l * (θ * V ω)) ∂μ)
      ≤ ENNReal.ofReal (φ ^ l * μ.real A) := ENNReal.ofReal_le_ofReal h2
    _ = ENNReal.ofReal (φ ^ l) * μ A := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hφ0.le l), ofReal_measureReal]

/-- **How fast is enough, one round (Proposition 11.16(a)).** Each round leaves a share `r0` of the level and adds `w t
· W t`, `W t ≥ 0`. The doses may depend on the past, with `E[exp (θ W t) | past] ≤ φ`, and the work falls no faster
than by `β` a round, `r0 < β`. Then the chance that the level after round `t` passes `x` is at most `φ ^ (1 / (1 − r0 /
β)) · exp (−θ x / w t)`. Integrability of `exp (θ W t)` is asked because Mathlib's conditional expectation of a
function that is not integrable is zero, so without it the bound on the conditional mean would say nothing. -/
theorem log_decline_sufficient [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ)
    (W X : ℕ → Ω → ℝ) (x r0 β θ φ : ℝ) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hrβ : r0 < β)
    (hθ : 0 < θ) (hφ : 1 ≤ φ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hW0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω)
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, μ[fun ω => Real.exp (θ * W t ω) | F t] ≤ᵐ[μ] fun _ => φ)
    (hX0 : ∀ ω, X 0 ω = 0) (hX : ∀ t ω, X (t + 1) ω = r0 * X t ω + w t * W t ω)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    μ.real {ω | x < X (t + 1) ω} ≤ φ ^ (1 / (1 - r0 / β)) * Real.exp (-(θ * x / w t)) := by
  have hβ : 0 < β := lt_of_le_of_lt hr0 hrβ
  have hφ0 : 0 < φ := by linarith
  set r : ℝ := r0 / β with hr
  have hr_nn : 0 ≤ r := div_nonneg hr0 hβ.le
  have hr_lt : r < 1 := (div_lt_one hβ).2 hrβ
  have hXm : ∀ t, Measurable[F t] (X t) := by
    intro t
    induction t with
    | zero =>
      have : X 0 = fun _ => 0 := funext hX0
      rw [this]; exact measurable_const
    | succ t ih =>
      have : X (t + 1) = fun ω => r0 * X t ω + w t * W t ω := funext (hX t)
      rw [this]
      exact ((ih.mono (F.mono (Nat.le_succ t)) le_rfl).const_mul r0).add ((hWm t).const_mul (w t))
  have hWm' : ∀ t, Measurable (W t) := fun t => (hWm t).mono (F.le _) le_rfl
  have hXm' : ∀ t, Measurable (X t) := fun t => (hXm t).mono (F.le _) le_rfl
  have hnn : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ X t ω := by
    filter_upwards [ae_all_iff.2 hW0] with ω hω t
    induction t with
    | zero => rw [hX0]
    | succ t ih => rw [hX t ω]; exact add_nonneg (mul_nonneg hr0 ih) (mul_nonneg (hw t).le (hω t))
  -- the exponential moment of the level over the work, at every tilt `l ≤ 1`
  have key : ∀ t : ℕ, ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (l * (θ * (X (t + 1) ω / w t)))) ∂μ
        ≤ ENNReal.ofReal (φ ^ (l * ∑ k ∈ range (t + 1), r ^ k)) := by
    intro t
    induction t with
    | zero =>
      intro l hl0 hl1
      have h1 := lintegral_tilt_le (F.le 0) (W 0) (hWm' 0) θ φ l hφ hl0 hl1 (hint 0)
        (hcond 0) (fun _ => 1) measurable_const
      have h2 : ∀ ω, X (0 + 1) ω / w 0 = W 0 ω := fun ω => by
        rw [hX 0 ω, hX0 ω, mul_zero, zero_add, mul_div_cancel_left₀ _ (hw 0).ne']
      simp only [h2]
      simpa using h1
    | succ t ih =>
      intro l hl0 hl1
      have h1 := lintegral_tilt_le (F.le (t + 1)) (W (t + 1)) (hWm' _) θ φ l hφ hl0 hl1
        (hint _) (hcond _)
        (fun ω => ENNReal.ofReal (Real.exp ((l * r) * (θ * (X (t + 1) ω / w t)))))
        ((((((hXm (t + 1)).div_const (w t)).const_mul θ).const_mul (l * r)).exp).ennreal_ofReal)
      calc ∫⁻ ω, ENNReal.ofReal (Real.exp (l * (θ * (X (t + 1 + 1) ω / w (t + 1))))) ∂μ
          ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp ((l * r) * (θ * (X (t + 1) ω / w t))))
              * ENNReal.ofReal (Real.exp (l * (θ * W (t + 1) ω))) ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hnn] with ω hω
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
            have h3 : X (t + 1 + 1) ω / w (t + 1) ≤ r * (X (t + 1) ω / w t) + W (t + 1) ω := by
              rw [hX (t + 1) ω, add_div, mul_div_cancel_left₀ _ (hw (t + 1)).ne']
              have h4 : r0 * X (t + 1) ω / w (t + 1) ≤ r0 * X (t + 1) ω / (β * w t) :=
                div_le_div_of_nonneg_left (mul_nonneg hr0 (hω _)) (mul_pos hβ (hw t)) (hβw t)
              have h5 : r0 * X (t + 1) ω / (β * w t) = r * (X (t + 1) ω / w t) := by
                rw [hr, div_mul_div_comm]
              linarith
            have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hl0 hθ.le)
            nlinarith [h6]
        _ ≤ ENNReal.ofReal (φ ^ l)
              * ∫⁻ ω, ENNReal.ofReal (Real.exp ((l * r) * (θ * (X (t + 1) ω / w t)))) ∂μ := h1
        _ ≤ ENNReal.ofReal (φ ^ l) * ENNReal.ofReal (φ ^ (l * r * ∑ k ∈ range (t + 1), r ^ k)) :=
            mul_le_mul' le_rfl (ih (l * r) (mul_nonneg hl0 hr_nn) ((mul_le_of_le_one_right hl0 hr_lt.le).trans hl1))
        _ = ENNReal.ofReal (φ ^ (l * ∑ k ∈ range (t + 1 + 1), r ^ k)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hφ0.le _), ← Real.rpow_add hφ0,
              geom_sum_succ (x := r) (n := t + 1)]
            congr 2; ring
  have hS : ∑ k ∈ range (t + 1), r ^ k ≤ 1 / (1 - r) := by
    rw [one_div, ← tsum_geometric_of_lt_one hr_nn hr_lt]
    exact (summable_geometric_of_lt_one hr_nn hr_lt).sum_le_tsum _ fun k _ => pow_nonneg hr_nn k
  have h1 := key t 1 zero_le_one le_rfl
  simp only [one_mul] at h1
  have hmeas : Measurable fun ω => ENNReal.ofReal (Real.exp (θ * (X (t + 1) ω / w t))) :=
    (((hXm' (t + 1)).div_const (w t)).const_mul θ).exp.ennreal_ofReal
  have hε : ENNReal.ofReal (Real.exp (θ * x / w t)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have h2 : μ {ω | x < X (t + 1) ω}
      ≤ ENNReal.ofReal (φ ^ (1 / (1 - r)) * Real.exp (-(θ * x / w t))) := by
    calc μ {ω | x < X (t + 1) ω}
        ≤ μ {ω | ENNReal.ofReal (Real.exp (θ * x / w t))
            ≤ ENNReal.ofReal (Real.exp (θ * (X (t + 1) ω / w t)))} := by
          refine measure_mono fun ω hω => ?_
          have hω' : x < X (t + 1) ω := hω
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hω'.le (hw t).le) hθ.le
      _ ≤ (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (X (t + 1) ω / w t))) ∂μ)
            / ENNReal.ofReal (Real.exp (θ * x / w t)) :=
          meas_ge_le_lintegral_div hmeas.aemeasurable hε ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (φ ^ (1 / (1 - r))) / ENNReal.ofReal (Real.exp (θ * x / w t)) := by
          refine ENNReal.div_le_div_right (h1.trans (ENNReal.ofReal_le_ofReal ?_)) _
          exact Real.rpow_le_rpow_of_exponent_le hφ hS
      _ = ENNReal.ofReal (φ ^ (1 / (1 - r)) * Real.exp (-(θ * x / w t))) := by
          rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_neg, div_eq_mul_inv]
  have h3 : 0 ≤ φ ^ (1 / (1 - r)) * Real.exp (-(θ * x / w t)) := by positivity
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal h3 h2

/-- **How fast is enough, forever.** Under the premises of `log_decline_sufficient`, the chance of ever passing
`x ≥ 0` is at most the sum of the rounds' bounds. -/
theorem log_decline_forever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ)
    (W X : ℕ → Ω → ℝ) (x r0 β θ φ : ℝ) (hx : 0 ≤ x) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0)
    (hrβ : r0 < β) (hθ : 0 < θ) (hφ : 1 ≤ φ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hW0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω)
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, μ[fun ω => Real.exp (θ * W t ω) | F t] ≤ᵐ[μ] fun _ => φ)
    (hX0 : ∀ ω, X 0 ω = 0) (hX : ∀ t ω, X (t + 1) ω = r0 * X t ω + w t * W t ω)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) :
    μ {ω | ∃ t, x < X t ω}
      ≤ ∑' t, ENNReal.ofReal (φ ^ (1 / (1 - r0 / β)) * Real.exp (-(θ * x / w t))) := by
  have h1 : {ω | ∃ t, x < X t ω} ⊆ ⋃ t, {ω | x < X (t + 1) ω} := by
    rintro ω ⟨t, ht⟩
    cases t with
    | zero => rw [hX0] at ht; exact absurd ht (not_lt.2 hx)
    | succ t => exact Set.mem_iUnion.2 ⟨t, ht⟩
  refine (measure_mono h1).trans ((measure_iUnion_le _).trans (tsum_le_tsum fun t => ?_))
  rw [← ofReal_measureReal (μ := μ)]
  exact ENNReal.ofReal_le_ofReal
    (log_decline_sufficient F w W X x r0 β θ φ hw hr0 hrβ hθ hφ hWm hW0 hint hcond hX0 hX hβw t)

/-- (helper) The work `c / log (t + n)` falls no faster than by `β` a round as soon as `β · log (n + 1) ≤ log n`. -/
theorem log_schedule_ratio (n : ℕ) (hn : 2 ≤ n) (β c : ℝ) (hc : 0 < c)
    (hβ : β * Real.log (n + 1) ≤ Real.log n) (t : ℕ) :
    β * (c / Real.log ((t : ℝ) + n)) ≤ c / Real.log (((t + 1 : ℕ) : ℝ) + n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hL0 : 0 < Real.log n := Real.log_pos (by linarith)
  have hL1 : 0 < Real.log ((t : ℝ) + n) := Real.log_pos (by linarith)
  have e : (((t + 1 : ℕ) : ℝ) + n) = (t : ℝ) + n + 1 := by push_cast; ring
  rw [e]
  have hL2 : 0 < Real.log ((t : ℝ) + n + 1) := Real.log_pos (by linarith)
  have hLn : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
  -- the step of the logarithm falls and the logarithm rises
  have h1 : Real.log ((t : ℝ) + n + 1) - Real.log ((t : ℝ) + n)
      ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
    rw [← Real.log_div (by linarith) (by linarith), ← Real.log_div (by linarith) (by linarith)]
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h2 : Real.log n ≤ Real.log ((t : ℝ) + n) := Real.log_le_log (by linarith) (by linarith)
  have h3 : β * Real.log ((t : ℝ) + n + 1) ≤ Real.log ((t : ℝ) + n) := by
    rcases le_or_gt β 0 with h | h
    · exact (mul_nonpos_of_nonpos_of_nonneg h hL2.le).trans hL1.le
    · have h4 : β ≤ 1 := by
        by_contra hcon
        push Not at hcon
        have : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
          Real.log_le_log (by linarith) (by linarith)
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 h.le]
  rw [mul_div_assoc', div_le_div_iff₀ hL1 hL2]
  nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]

/-- **The logarithmic schedule is enough.** With work `c / log (t + n)`, `n ≥ 2` large enough that `β · log (n + 1) ≤
log n`, the chance of ever passing `x` is at most a constant times `∑ t, (t + n) ^ (−θ x / c)`. The theorem does not
say when that sum is finite: it is exactly when `c < θ x`, by `Veil.RecoveringIII.charge_finite_iff`. -/
theorem log_schedule_forever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (n : ℕ) (hn : 2 ≤ n)
    (W X : ℕ → Ω → ℝ) (x r0 β θ φ c : ℝ) (hx : 0 ≤ x) (hc : 0 < c) (hr0 : 0 ≤ r0)
    (hrβ : r0 < β) (hθ : 0 < θ) (hφ : 1 ≤ φ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hW0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω)
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, μ[fun ω => Real.exp (θ * W t ω) | F t] ≤ᵐ[μ] fun _ => φ)
    (hX0 : ∀ ω, X 0 ω = 0)
    (hX : ∀ (t : ℕ) ω, X (t + 1) ω = r0 * X t ω + c / Real.log ((t : ℝ) + n) * W t ω)
    (hβ : β * Real.log (n + 1) ≤ Real.log n) :
    μ {ω | ∃ t, x < X t ω}
      ≤ ENNReal.ofReal (φ ^ (1 / (1 - r0 / β)))
        * ∑' t : ℕ, ENNReal.ofReal (((t : ℝ) + n) ^ (-(θ * x / c))) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : ∀ t : ℕ, 0 < Real.log ((t : ℝ) + n) := fun t =>
    Real.log_pos (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  have h1 := log_decline_forever F (fun t : ℕ => c / Real.log ((t : ℝ) + n)) W X x r0 β θ φ hx
    (fun t => div_pos hc (hL t)) hr0 hrβ hθ hφ hWm hW0 hint hcond hX0 hX
    (fun t => log_schedule_ratio n hn β c hc hβ t)
  refine h1.trans (le_of_eq ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun t => ?_
  have ht : 0 < (t : ℝ) + n := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _), Real.rpow_def_of_pos ht]
  congr 3
  have := (hL t).ne'
  field_simp

/-- **Any tolerance is met (Proposition 11.16(c)).** If the level fades, `r0 < 1`, and `c < θ x`, then for every
tolerance `ε > 0` there is a start `N`, fixed by the numbers alone, such that with work `c / log (t + n)`, `n ≥ N`, the
chance of ever passing `x` is at most `ε`, for every process of doses with `E[exp (θ W t) | past] ≤ φ`. -/
theorem log_schedule_any_tolerance (x r0 θ φ c : ℝ) (ε : ℝ≥0∞) (hε : ε ≠ 0) (hc : 0 < c)
    (hr0 : 0 ≤ r0) (hr1 : r0 < 1) (hθ : 0 < θ) (hφ : 1 ≤ φ) (hcx : c < θ * x) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (Ω : Type*) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ),
        (∀ t, Measurable[F (t + 1)] (W t)) → (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) →
        (∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ) →
        (∀ t, μ[fun ω => Real.exp (θ * W t ω) | F t] ≤ᵐ[μ] fun _ => φ) →
        (∀ ω, X 0 ω = 0) →
        (∀ (t : ℕ) ω, X (t + 1) ω = r0 * X t ω + c / Real.log ((t : ℝ) + n) * W t ω) →
        μ {ω | ∃ t, x < X t ω} ≤ ε := by
  have hx : 0 ≤ x := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨β, hβ0, hβ1⟩ := exists_between hr1
  have hp1 : 1 < θ * x / c := (one_lt_div hc).2 hcx
  -- the logarithm's ratio is in the end above `β`
  have h1 : ∀ᶠ n : ℕ in atTop, β * Real.log ((n : ℝ) + 1) ≤ Real.log n := by
    have h2 : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [h2.eventually_ge_atTop (β * Real.log 2 / (1 - β)), eventually_ge_atTop 1]
      with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h3 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    rw [div_le_iff₀ (by linarith)] at hn
    nlinarith [mul_le_mul_of_nonneg_left h3 (hr0.trans hβ0.le)]
  -- the tails of the series fall to zero
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (φ ^ (1 / (1 - r0 / β)))
      * ∑' t : ℕ, ENNReal.ofReal (((t : ℝ) + n) ^ (-(θ * x / c)))) atTop (𝓝 0) := by
    have h3 : Summable fun n : ℕ => (n : ℝ) ^ (-(θ * x / c)) :=
      Real.summable_nat_rpow.2 (by linarith)
    have h4 := ENNReal.tendsto_sum_nat_add (fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ (-(θ * x / c))))
      h3.tsum_ofReal_ne_top
    have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (φ ^ (1 / (1 - r0 / β)))) h4
      (Or.inr ENNReal.ofReal_ne_top)
    simpa using h5
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h1.and (h2.eventually_lt_const (pos_iff_ne_zero.2 hε)))
  refine ⟨max N 2, le_max_right _ _, fun n hn Ω mΩ μ _ F W X hWm hW0 hint hcond hX0 hX => ?_⟩
  obtain ⟨h6, h7⟩ := hN n ((le_max_left _ _).trans hn)
  exact (log_schedule_forever F n ((le_max_right _ _).trans hn) W X x r0 β θ φ c hx hc hr0 hβ0 hθ hφ
    hWm hW0 hint hcond hX0 hX h6).trans h7.le

/-- **The total work is unbounded** under the logarithmic schedule, though each round's work falls to zero. -/
theorem log_schedule_total_work (n : ℕ) (hn : 2 ≤ n) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun T => ∑ t ∈ range T, c / Real.log ((t : ℝ) + n)) atTop atTop := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : ∀ t : ℕ, 0 < Real.log ((t : ℝ) + n) := fun t =>
    Real.log_pos (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg fun t => (div_pos hc (hpos t)).le).1 ?_
  intro h
  have h1 : Summable fun t : ℕ => c * (1 / ((t : ℝ) + n)) := by
    refine Summable.of_nonneg_of_le (fun t => by positivity) (fun t => ?_) h
    have h0 : (0 : ℝ) < (t : ℝ) + n := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left hc.le (hpos t) (Real.log_le_self h0.le)
  have h2 := (summable_mul_left_iff hc.ne').1 h1
  have h3 : Summable fun t : ℕ => 1 / ((t + n : ℕ) : ℝ) := by simpa using h2
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff n).1 h3)

/-- (helper) The chance that all of countably many independent events occur is the infinite product of their chances.
-/
theorem hasProd_prob_iInter (A : ℕ → Set Ω) (hA : ∀ t, MeasurableSet (A t))
    (hind : iIndepSet A μ) : HasProd (fun t => μ.real (A t)) (μ.real (⋂ t, A t)) := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := fun s : Finset ℕ => ⋂ t ∈ s, A t)
    (fun s => (Finset.measurableSet_biInter s fun t _ => hA t).nullMeasurableSet)
    (fun s s' hs => Set.biInter_subset_biInter_left hs) ⟨∅, measure_ne_top μ _⟩
  have e : ⋂ s : Finset ℕ, ⋂ t ∈ s, A t = ⋂ t, A t := by
    ext ω
    simp only [Set.mem_iInter]
    exact ⟨fun h t => h {t} t (mem_singleton_self t), fun h s t _ => h t⟩
  rw [e] at h1
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top μ (⋂ t, A t))).comp h1
  have h3 : (ENNReal.toReal ∘ (μ ∘ fun s : Finset ℕ => ⋂ t ∈ s, A t))
      = fun s : Finset ℕ => ∏ t ∈ s, μ.real (A t) := by
    funext s
    simp only [Function.comp_apply, hind.meas_biInter, ENNReal.toReal_prod, measureReal_def]
  rw [h3] at h2
  simpa [HasProd, measureReal_def] using h2

/-- (helper) `∏ (n = 2, …, T + 1), (1 − 1 / n ^ 2) = (T + 2) / (2 (T + 1))`. -/
theorem prod_one_sub_sq (T : ℕ) :
    ∏ t ∈ range T, (1 - ((t : ℝ) + 2) ^ (-(2 : ℝ))) = ((T : ℝ) + 2) / (2 * ((T : ℝ) + 1)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have h1 : (0 : ℝ) < (T : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (T : ℝ) + 2 := by positivity
    rw [prod_range_succ, ih, Real.rpow_neg h2.le, Real.rpow_two]
    push_cast
    have h3 : (T : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- **The exact order when the level keeps nothing from round to round (Proposition 11.16(c)).** The doses are
independent with `P(W > y) = exp (−θ0 y)`, round `t` does work `c / log (t + 2)`, and nothing is left of it the round
after. The chance of never passing `x` is `∏ t, (1 − (t + 2) ^ (−θ0 x / c))`. It is zero when `c ≥ θ0 x`, positive when
`c < θ0 x`, and exactly `1 / 2` when `c = θ0 x / 2`. -/
theorem log_decline_memoryless (W : ℕ → Ω → ℝ) (x c θ0 : ℝ) (hx : 0 < x) (hc : 0 < c)
    (hθ0 : 0 < θ0) (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W μ)
    (htail : ∀ t y, 0 ≤ y → μ.real {ω | y < W t ω} = Real.exp (-(θ0 * y))) :
    HasProd (fun t : ℕ => 1 - ((t : ℝ) + 2) ^ (-(θ0 * x / c)))
      (μ.real {ω | ∀ t : ℕ, c / Real.log ((t : ℝ) + 2) * W t ω ≤ x}) ∧
    (θ0 * x ≤ c → μ.real {ω | ∀ t : ℕ, c / Real.log ((t : ℝ) + 2) * W t ω ≤ x} = 0) ∧
    (c < θ0 * x → 0 < μ.real {ω | ∀ t : ℕ, c / Real.log ((t : ℝ) + 2) * W t ω ≤ x}) ∧
    (c = θ0 * x / 2 → μ.real {ω | ∀ t : ℕ, c / Real.log ((t : ℝ) + 2) * W t ω ≤ x} = 1 / 2) := by
  have hprob : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hb : ∀ t : ℕ, (1 : ℝ) < (t : ℝ) + 2 := fun t => by
    linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hL : ∀ t : ℕ, 0 < Real.log ((t : ℝ) + 2) := fun t => Real.log_pos (hb t)
  have hw : ∀ t : ℕ, 0 < c / Real.log ((t : ℝ) + 2) := fun t => div_pos hc (hL t)
  set p : ℝ := θ0 * x / c with hp
  have hp0 : 0 < p := by positivity
  have htail' : ∀ t : ℕ, μ.real {ω | x / (c / Real.log ((t : ℝ) + 2)) < W t ω}
      = ((t : ℝ) + 2) ^ (-p) := by
    intro t
    rw [htail t _ (div_pos hx (hw t)).le, Real.rpow_def_of_pos (by linarith [hb t]), hp]
    congr 1
    have := (hL t).ne'
    field_simp
  let A : ℕ → Set Ω := fun t => W t ⁻¹' Set.Iic (x / (c / Real.log ((t : ℝ) + 2)))
  have hA : ∀ t, MeasurableSet (A t) := fun t => hWm t measurableSet_Iic
  have hAind : iIndepSet A μ := by
    rw [iIndepSet_iff_meas_biInter hA]
    intro J
    exact hind.meas_biInter fun i _ => ⟨_, measurableSet_Iic, rfl⟩
  have hAμ : ∀ t : ℕ, μ.real (A t) = 1 - ((t : ℝ) + 2) ^ (-p) := by
    intro t
    have h1 : (A t)ᶜ = {ω | x / (c / Real.log ((t : ℝ) + 2)) < W t ω} := by
      ext ω; simp [A]
    have h2 := probReal_compl_eq_one_sub (μ := μ) (hA t)
    rw [h1, htail' t] at h2
    linarith
  have hset : {ω | ∀ t : ℕ, c / Real.log ((t : ℝ) + 2) * W t ω ≤ x} = ⋂ t, A t := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, A, Set.mem_preimage, Set.mem_Iic]
    refine forall_congr' fun t => ?_
    rw [le_div_iff₀ (hw t), mul_comm]
  have hprod : HasProd (fun t : ℕ => 1 - ((t : ℝ) + 2) ^ (-p))
      (μ.real {ω | ∀ t : ℕ, c / Real.log ((t : ℝ) + 2) * W t ω ≤ x}) := by
    rw [hset]
    have := hasProd_prob_iInter A hA hAind
    simpa only [hAμ] using this
  have hsummable : Summable (fun t : ℕ => ((t : ℝ) + 2) ^ (-p)) ↔ 1 < p := by
    have h1 := summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ (-p)) 2
    rw [Real.summable_nat_rpow, neg_lt_neg_iff] at h1
    simpa using h1
  refine ⟨hprod, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hp1 : ¬ 1 < p := by rw [not_lt, hp, div_le_one hc]; exact h
    have h1 : ∑' t : ℕ, μ {ω | x / (c / Real.log ((t : ℝ) + 2)) < W t ω} = ∞ := by
      by_contra hcon
      refine hp1 (hsummable.1 ?_)
      have := ENNReal.summable_toReal hcon
      simpa only [← measureReal_def, htail'] using this
    have h2 := exceeds_of_tsum_eq_top (fun t : ℕ => c / Real.log ((t : ℝ) + 2)) W
      (fun t ω => c / Real.log ((t : ℝ) + 2) * W t ω) x hw hWm hind
      (fun t => Eventually.of_forall fun ω => le_rfl) h1
    have h3 : ∀ᵐ ω ∂μ, ¬ ∀ t : ℕ, c / Real.log ((t : ℝ) + 2) * W t ω ≤ x := by
      filter_upwards [h2] with ω hω h4
      obtain ⟨t, ht⟩ := hω.exists
      exact absurd (h4 t) (not_le.2 ht)
    rw [ae_iff] at h3
    simp only [not_not] at h3
    rw [measureReal_def, h3, ENNReal.toReal_zero]
  · have hp1 : 1 < p := by rw [hp, one_lt_div hc]; exact h
    have h1 : ∏' t : ℕ, (1 + -((t : ℝ) + 2) ^ (-p)) ≠ 0 := by
      refine tprod_one_add_ne_zero_of_summable (fun t => ?_) ?_
      · have := Real.rpow_lt_one_of_one_lt_of_neg (hb t) (neg_neg_of_pos hp0)
        linarith
      · simpa only [norm_neg] using (hsummable.2 hp1).norm
    simp only [← sub_eq_add_neg] at h1
    rw [hprod.tprod_eq] at h1
    exact lt_of_le_of_ne measureReal_nonneg h1.symm
  · have hp2 : p = 2 := by rw [hp, h]; field_simp
    rw [hp2] at hprod
    have h1 := hprod.tendsto_prod_nat
    simp only [prod_one_sub_sq] at h1
    refine tendsto_nhds_unique h1 ?_
    have h2 : Tendsto (fun T : ℕ => 1 / 2 + 1 / 2 * (1 / ((T : ℝ) + 1))) atTop
        (𝓝 (1 / 2 + 1 / 2 * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).const_add _
    rw [mul_zero, add_zero] at h2
    refine h2.congr fun T => ?_
    have : (T : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

end Veil.Recovering
