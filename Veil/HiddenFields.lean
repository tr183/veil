/-
veil: release 55, a ledger whose fields are hidden, less its cryptography (Proposition 12.22(2), and what its checks
need). PROOFS, 22 December 2026.
The statements are those of statements/HiddenFields_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.HiddenFields: a ledger whose fields are hidden, less its cryptography

Proposition 12.22(2) of version 5: seats that sign on a proof and do not read the figures. The premise on the
cryptography is one number: `η` (the paper's `δ_com`) bounds the chance that, ever, some accepted entry's hidden figures
do not satisfy the kernel's inequality. Nothing here proves that a scheme meets it, and nothing here is about a
commitment or a proof system. Part 1 of Proposition 12.22 adds no term and has no theorem of its own.

1. `hidden_ledger_joint` (Proposition 12.22(2)): the allotments are shown and sum to at most `L₀` on every path; given what
   the bottleneck observes, the chance of a harm while the certificates hold and no entry has failed is at most the
   allotment. Then the chance of a severe harm, ever, is at most `L₀ + δ + η`. `hidden_ledger`: the same with the cover
   asked given the full state, hidden figures included, and only where the round's cost fits its allotment.
   `hidden_bound`, `hidden_bound_given`, `hidden_ideal`: the one-step forms. `hidden_attained`: the three terms add up,
   and none can be dropped. `failures_add`: `η` over an endless horizon is at most the sum of the rounds' failures.
   `schedule_sum`: a schedule of failures whose sum is at most `2 ^ -l`.
2. `sum_only_fails`, `sum_only_unbounded`, `ranges_suffice`: a check of the sum alone passes 107 and −7 against an
   allowance of 100, and so any overspend; with each figure shown not to be negative it bounds every share.
   `residues_need_ranges`, `no_wrap_iff`: where the check is on residues modulo `q`, a proof that a figure is not negative
   says nothing; `n` figures shown to be at most `b` are safe exactly when `n b < q`.
3. `threshold_iff`, `threshold_exists_iff`, `sharing_exists_iff`: with openings split among `N` holders so that any `k`
   can read, `f` holders can neither read nor block exactly when `f + 1 ≤ k ≤ N − f`, which is possible exactly when
   `N ≥ 2 f + 1`; no other way of splitting does better. `block_iff`: `N − k + 1` can block. In the paper the holders are
   the `Q` signers of an entry, who alone are sure to hold shares, so `N` is `Q` here: `worked_five_signers` gives `3` for
   Appendix D's `Q = 5` and `f = 2`. `worked_seven` is the case in which all seven seats are sure to hold shares.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Veil.HiddenFields

/-! ### 1. The bound with hidden fields -/

section Bound

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Proposition 12.22(2), one step.** Let `good` be the event that every accepted round's hidden figures satisfy the
kernel's inequality. If the chance of a severe harm together with `good` is at most `L₀ + δ`, and `good` fails with
chance at most `η`, the chance of a severe harm is at most `L₀ + δ + η`. -/
theorem hidden_bound (harm good : Set Ω) {L₀ δ η : ℝ} (h : μ.real (harm ∩ good) ≤ L₀ + δ)
    (hη : μ.real goodᶜ ≤ η) : μ.real harm ≤ L₀ + δ + η := by
  have h1 : harm ⊆ (harm ∩ good) ∪ goodᶜ := fun ω hω => by
    by_cases hg : ω ∈ good
    · exact .inl ⟨hω, hg⟩
    · exact .inr hg
  linarith [measureReal_mono (μ := μ) h1, measureReal_union_le (μ := μ) (harm ∩ good) goodᶜ]

/-- **The same, with the bound read as a chance given that the figures fit.** -/
theorem hidden_bound_given (harm good : Set Ω) (hg : MeasurableSet good) {L₀ δ η : ℝ} (h0 : 0 ≤ L₀ + δ)
    (h : (μ[|good]).real harm ≤ L₀ + δ) (hη : μ.real goodᶜ ≤ η) : μ.real harm ≤ L₀ + δ + η := by
  refine hidden_bound harm good ?_ hη
  have h1 : (μ[|good]).real harm * μ.real good = μ.real (good ∩ harm) := by
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul, cond_mul_eq_inter hg]
  rw [Set.inter_comm, ← h1]
  calc _ ≤ (L₀ + δ) * 1 := mul_le_mul h measureReal_le_one measureReal_nonneg h0
    _ = L₀ + δ := mul_one _

/-- **The same, with the bound proved for another run.** Let `harm'` be the severe harm in the run where the kernel sees
every figure, and let the two runs agree while no proof has failed. A bound of `L₀ + δ` for that run gives
`L₀ + δ + η` for the run with hidden fields. -/
theorem hidden_ideal (harm harm' good : Set Ω) {L₀ δ η : ℝ} (hsame : harm ∩ good ⊆ harm')
    (h : μ.real harm' ≤ L₀ + δ) (hη : μ.real goodᶜ ≤ η) : μ.real harm ≤ L₀ + δ + η := by
  exact hidden_bound harm good ((measureReal_mono hsame).trans h) hη

/-- **Hidden fields, round by round, with the cover asked given the full state (Theorem 5.1, second form).** `ℱ t` is
the full state before round `t` runs, hidden figures included. `harm t` is the event of a severe harm in round `t`, and
`cert t` the event that the certificates hold through it. `cost t` is the certified cost of the round's true figures
(the kernel's `c Top_m(e) + ∑ u e`), and `a t` the public allotment.
- *cover*: given the full state, where the cost fits the allotment, the chance of a harm while the certificates hold is at
  most the cost;
- *spend*: the allotments are never negative and sum to at most `L₀` on every path; they are public, so this needs no
  proof about hidden figures;
- *fit*: on the event `ok t`, that round `t`'s entry opens, in one way, to a step the kernel accepts, the cost fits the
  allotment. Nothing else is asked of `ok t`: it need not be known, to the kernel or in the full state.
If the certificates fail, ever, with chance at most `δ`, and `ok` fails, ever, with chance at most `η`, the chance of a
severe harm, ever, is at most `L₀ + δ + η`. -/
theorem hidden_ledger (ℱ : Filtration ℕ m) (harm cert ok : ℕ → Set Ω) (cost a : ℕ → Ω → ℝ) {L₀ δ η : ℝ}
    (hharm : ∀ t, MeasurableSet (harm t)) (hcert : ∀ t, MeasurableSet (cert t))
    (hcost : ∀ t, Measurable[ℱ t] (cost t)) (ha : ∀ t, Measurable[ℱ t] (a t))
    (hcover : ∀ t, ∀ᵐ ω ∂μ, cost t ω ≤ a t ω →
      (μ[(harm t ∩ cert t).indicator (fun _ => (1 : ℝ)) | ℱ t]) ω ≤ cost t ω)
    (ha0 : ∀ t ω, 0 ≤ a t ω) (hspend : ∀ T ω, ∑ t ∈ range T, a t ω ≤ L₀)
    (hfit : ∀ t, ∀ ω ∈ ok t, cost t ω ≤ a t ω)
    (hδ : μ.real (⋃ t, (cert t)ᶜ) ≤ δ) (hη : μ.real (⋃ t, (ok t)ᶜ) ≤ η) :
    μ.real (⋃ t, harm t) ≤ L₀ + δ + η := by
  have hL0 : 0 ≤ L₀ := by simpa using hspend 0 (nonempty_of_isProbabilityMeasure μ).some
  set fit : ℕ → Set Ω := fun t => {ω | cost t ω ≤ a t ω} with hfitdef
  have hfm : ∀ t, MeasurableSet[ℱ t] (fit t) := fun t => measurableSet_le (hcost t) (ha t)
  have hai : ∀ t, Integrable (a t) μ := by
    intro t
    refine Integrable.of_bound ((ha t).mono (ℱ.le t) le_rfl).aestronglyMeasurable L₀
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (ha0 t ω)]
    have h1 := hspend (t + 1) ω
    rw [sum_range_succ] at h1
    linarith [sum_nonneg fun s (_ : s ∈ range t) => ha0 s ω]
  have hround : ∀ t, μ.real (harm t ∩ cert t ∩ fit t) ≤ ∫ ω, a t ω ∂μ := by
    intro t
    have hi : Integrable ((harm t ∩ cert t).indicator fun _ => (1 : ℝ)) μ :=
      (integrable_const 1).indicator ((hharm t).inter (hcert t))
    have e : ∫ ω in fit t, (μ[(harm t ∩ cert t).indicator (fun _ => (1 : ℝ)) | ℱ t]) ω ∂μ =
        μ.real (harm t ∩ cert t ∩ fit t) := by
      rw [setIntegral_condExp (ℱ.le t) hi (hfm t), setIntegral_indicator ((hharm t).inter (hcert t)),
        setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    rw [← e]
    calc _ ≤ ∫ ω in fit t, a t ω ∂μ := by
          refine setIntegral_mono_on_ae integrable_condExp.integrableOn (hai t).integrableOn (ℱ.le t _ (hfm t)) ?_
          filter_upwards [hcover t] with ω h hω
          exact (h hω).trans hω
      _ ≤ ∫ ω, a t ω ∂μ := setIntegral_le_integral (hai t) (Filter.Eventually.of_forall (ha0 t))
  have hsum : μ (⋃ t, harm t ∩ cert t ∩ fit t) ≤ ENNReal.ofReal L₀ := by
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_of_sum_range_le fun T => ?_)
    have h1 : ∑ t ∈ range T, μ.real (harm t ∩ cert t ∩ fit t) ≤ L₀ := by
      calc _ ≤ ∑ t ∈ range T, ∫ ω, a t ω ∂μ := sum_le_sum fun t _ => hround t
        _ = ∫ ω, ∑ t ∈ range T, a t ω ∂μ := (integral_finsetSum _ fun t _ => hai t).symm
        _ ≤ ∫ _ω, L₀ ∂μ := integral_mono (integrable_finsetSum _ fun t _ => hai t) (integrable_const _)
            fun ω => hspend T ω
        _ = L₀ := by simp
    calc ∑ t ∈ range T, μ (harm t ∩ cert t ∩ fit t)
        = ENNReal.ofReal (∑ t ∈ range T, μ.real (harm t ∩ cert t ∩ fit t)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun t _ => measureReal_nonneg]
          exact sum_congr rfl fun t _ => (ofReal_measureReal).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal h1
  have hsum' : μ.real (⋃ t, harm t ∩ cert t ∩ fit t) ≤ L₀ := ENNReal.toReal_le_of_le_ofReal hL0 hsum
  have hsub : (⋃ t, harm t) ⊆ (⋃ t, harm t ∩ cert t ∩ fit t) ∪ (⋃ t, (cert t)ᶜ) ∪ ⋃ t, (ok t)ᶜ := by
    intro ω hω
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hω
    by_cases h1 : ω ∈ cert t
    · by_cases h2 : ω ∈ ok t
      · exact .inl (.inl (Set.mem_iUnion.2 ⟨t, ⟨ht, h1⟩, hfit t ω h2⟩))
      · exact .inr (Set.mem_iUnion.2 ⟨t, h2⟩)
    · exact .inl (.inr (Set.mem_iUnion.2 ⟨t, h1⟩))
  have h2 := measureReal_mono (μ := μ) hsub
  have h3 := measureReal_union_le (μ := μ) ((⋃ t, harm t ∩ cert t ∩ fit t) ∪ ⋃ t, (cert t)ᶜ) (⋃ t, (ok t)ᶜ)
  have h4 := measureReal_union_le (μ := μ) (⋃ t, harm t ∩ cert t ∩ fit t) (⋃ t, (cert t)ᶜ)
  linarith

/-- **Proposition 12.22(2): the cover asked on the joint event** (as Corollary 5.2's second form asks it). `𝒪 t` is
what the bottleneck has observed before round `t`, and the premise is that, given it, the chance of a harm while the
certificates hold and no entry has failed is at most the public allotment. The events `ok t` need not be in `𝒪 t`. -/
theorem hidden_ledger_joint (𝒪 : Filtration ℕ m) (harm cert ok : ℕ → Set Ω) (a : ℕ → Ω → ℝ) {L₀ δ η : ℝ}
    (hharm : ∀ t, MeasurableSet (harm t)) (hcert : ∀ t, MeasurableSet (cert t)) (hok : ∀ t, MeasurableSet (ok t))
    (ha : ∀ t, Measurable[𝒪 t] (a t))
    (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ[(harm t ∩ (cert t ∩ ok t)).indicator (fun _ => (1 : ℝ)) | 𝒪 t]) ω ≤ a t ω)
    (ha0 : ∀ t ω, 0 ≤ a t ω) (hspend : ∀ T ω, ∑ t ∈ range T, a t ω ≤ L₀)
    (hδ : μ.real (⋃ t, (cert t)ᶜ) ≤ δ) (hη : μ.real (⋃ t, (ok t)ᶜ) ≤ η) :
    μ.real (⋃ t, harm t) ≤ L₀ + δ + η := by
  have h1 : μ.real (⋃ t, (cert t ∩ ok t)ᶜ) ≤ δ + η := by
    have e : (⋃ t, (cert t ∩ ok t)ᶜ) = (⋃ t, (cert t)ᶜ) ∪ ⋃ t, (ok t)ᶜ := by
      simp only [Set.compl_inter, Set.iUnion_union_distrib]
    rw [e]
    linarith [measureReal_union_le (μ := μ) (⋃ t, (cert t)ᶜ) (⋃ t, (ok t)ᶜ)]
  have h2 := hidden_ledger (μ := μ) 𝒪 harm (fun t => cert t ∩ ok t) (fun _ => Set.univ) a a (η := 0) hharm
    (fun t => (hcert t).inter (hok t)) ha ha (fun t => (hcover t).mono fun ω h _ => h) ha0 hspend
    (fun t ω _ => le_rfl) h1 (by simp)
  linarith

/-- **None of the three terms can be dropped.** For all `L₀, δ, η ≥ 0` with sum at most `1` there is a law under which
the harm together with `good` has chance exactly `L₀ + δ`, `good` fails with chance exactly `η`, and the harm has chance
exactly `L₀ + δ + η`. -/
theorem hidden_attained {L₀ δ η : ℝ} (hL : 0 ≤ L₀) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (h1 : L₀ + δ + η ≤ 1) :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (harm good : Set ℝ), MeasurableSet harm ∧ MeasurableSet good ∧
      ν.real (harm ∩ good) = L₀ + δ ∧ ν.real goodᶜ = η ∧ ν.real harm = L₀ + δ + η := by
  set ν : Measure ℝ := volume.restrict (Set.Icc 0 1) with hν
  have hprob : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  have hI : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ν.real (Set.Ico a b) = b - a := by
    intro a b ha hab hb
    rw [hν, measureReal_restrict_apply measurableSet_Ico, Set.inter_eq_left.2
      (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)), Real.volume_real_Ico_of_le hab]
  refine ⟨ν, hprob, Set.Ico 0 (L₀ + δ + η), (Set.Ico (L₀ + δ) (L₀ + δ + η))ᶜ, measurableSet_Ico,
    measurableSet_Ico.compl, ?_, ?_, ?_⟩
  · have e : Set.Ico 0 (L₀ + δ + η) ∩ (Set.Ico (L₀ + δ) (L₀ + δ + η))ᶜ = Set.Ico 0 (L₀ + δ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_compl_iff, not_and, not_lt]
      constructor
      · rintro ⟨⟨h2, h3⟩, h4⟩
        exact ⟨h2, not_le.1 fun h => absurd (h4 h) (not_le.2 h3)⟩
      · rintro ⟨h2, h3⟩
        exact ⟨⟨h2, by linarith⟩, fun h => absurd h (not_le.2 h3)⟩
    rw [e, hI 0 (L₀ + δ) le_rfl (by linarith) (by linarith)]; ring
  · rw [compl_compl, hI (L₀ + δ) (L₀ + δ + η) (by linarith) (by linarith) h1]; ring
  · rw [hI 0 (L₀ + δ + η) le_rfl (by linarith) h1]; ring

/-- **The failures of single proofs add.** If round `t`'s entry fails with chance at most `e t`, some entry fails, ever,
with chance at most `∑ e t`, whatever the dependence between them; so over an endless horizon it is enough that the
rounds' errors have a finite sum. -/
theorem failures_add (ok : ℕ → Set Ω) (e : ℕ → ℝ) (he0 : ∀ t, 0 ≤ e t) (he : Summable e)
    (h : ∀ t, μ.real (ok t)ᶜ ≤ e t) : μ.real (⋃ t, (ok t)ᶜ) ≤ ∑' t, e t := by
  refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg he0) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg he0 he]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun t => ?_)
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (h t)

omit [IsProbabilityMeasure μ] in
/-- **A schedule with a finite sum.** Group the entries in blocks `i = 0, 1, 2, …` of `2 ^ i` entries each. If each
entry of block `i` fails with chance at most `2 ^ -(l + 2 i + 1)`, some entry fails, ever, with chance at most `2 ^
-l`. -/
theorem schedule_sum (l : ℕ) (bad : (Σ i : ℕ, Fin (2 ^ i)) → Set Ω)
    (h : ∀ x, μ (bad x) ≤ (2⁻¹ : ℝ≥0∞) ^ (l + 2 * x.1 + 1)) : μ (⋃ x, bad x) ≤ (2⁻¹ : ℝ≥0∞) ^ l := by
  calc μ (⋃ x, bad x) ≤ ∑' x, μ (bad x) := measure_iUnion_le _
    _ ≤ ∑' x : (Σ i : ℕ, Fin (2 ^ i)), (2⁻¹ : ℝ≥0∞) ^ (l + 2 * x.1 + 1) := tsum_le_tsum h
    _ = ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ l * 2⁻¹ ^ (i + 1) := by
        rw [tsum_sigma']
        refine tsum_congr fun i => ?_
        simp only [tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h2 : (2 : ℝ≥0∞) ^ i * 2⁻¹ ^ i = 1 := by
          rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
        calc (2 : ℝ≥0∞) ^ i * 2⁻¹ ^ (l + 2 * i + 1) = (2 ^ i * 2⁻¹ ^ i) * (2⁻¹ ^ l * 2⁻¹ ^ (i + 1)) := by ring
          _ = _ := by rw [h2, one_mul]
    _ = (2⁻¹ : ℝ≥0∞) ^ l := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

end Bound

/-! ### 2. A check of the sum alone -/

/-- **A check of the sum alone does not suffice.** Hidden shares of `107` and `-7` sum to `100` and pass an allowance of
`100`, while the first ledger, which holds `107`, passes it by `7`: the exposure at work is `107`. -/
theorem sum_only_fails :
    ∃ x : Fin 2 → ℤ, ∑ i, x i ≤ 100 ∧ x 0 = 107 ∧ x 1 = -7 ∧ 100 < x 0 ∧ ∑ i, max (x i) 0 = 107 := by
  exact ⟨![107, -7], by simp, by simp, by simp, by simp, by simp⟩

/-- **It bounds nothing.** For every allowance `a` and every `b` there are two hidden figures whose sum passes `a` and
of which the first is above `b`. -/
theorem sum_only_unbounded (a b : ℤ) : ∃ x : Fin 2 → ℤ, ∑ i, x i ≤ a ∧ b < x 0 := by
  exact ⟨![b + 1, a - (b + 1)], by simp, by simp⟩

/-- **With ranges the check of the sum suffices.** If no figure is negative, a sum of at most `a` bounds every figure
and every partial sum by `a`. -/
theorem ranges_suffice {ι : Type*} [Fintype ι] (x : ι → ℤ) (hx : ∀ i, 0 ≤ x i) {a : ℤ} (h : ∑ i, x i ≤ a) :
    (∀ i, x i ≤ a) ∧ (∀ T : Finset ι, ∑ i ∈ T, x i ≤ a) ∧ ∑ i, max (x i) 0 ≤ a := by
  have h1 : ∀ T : Finset ι, ∑ i ∈ T, x i ≤ a := fun T =>
    (sum_le_sum_of_subset_of_nonneg (subset_univ T) fun i _ _ => hx i).trans h
  refine ⟨fun i => by simpa using h1 {i}, h1, ?_⟩
  simpa [max_eq_left (hx _)] using h

/-- **Where sums are taken modulo `q`, "not negative" is no range.** Every residue is one of `0, …, q - 1`. The figures
`107` and `q - 7`, both in that range, have the residue sum `100`; for `q = 1009` they are `107` and `1002`. -/
theorem residues_need_ranges (q : ℕ) (hq : 107 < q) :
    ∃ x : Fin 2 → ℕ, (∀ i, x i < q) ∧ ((∑ i, x i : ℕ) : ZMod q) = ((100 : ℕ) : ZMod q) ∧ x 0 = 107 ∧
      ∑ i, x i = q + 100 := by
  have hs : ∑ i, (![107, q - 7] : Fin 2 → ℕ) i = q + 100 := by simp; omega
  refine ⟨![107, q - 7], ?_, ?_, rfl, hs⟩
  · intro i; fin_cases i
    · simpa using hq
    · simp; omega
  · rw [hs]; simp

/-- (helper) Every total up to `n b` is a sum of `n` figures of at most `b`. -/
theorem exists_sum_eq (b : ℕ) : ∀ n s : ℕ, s ≤ n * b → ∃ x : Fin n → ℕ, (∀ i, x i ≤ b) ∧ ∑ i, x i = s := by
  intro n
  induction n with
  | zero => intro s hs; exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp at hs; simp [hs]⟩
  | succ n ih =>
    intro s hs
    obtain ⟨x, hx, hsum⟩ := ih (s - min s b) (by
      rw [Nat.succ_mul] at hs
      rcases le_total s b with h | h
      · rw [min_eq_left h]; simp
      · rw [min_eq_right h]; omega)
    refine ⟨Fin.cons (min s b) x, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hx j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hsum]
      exact Nat.add_sub_cancel' (min_le_left s b)

/-- **How wide a range may be.** Let `n` hidden figures each be shown to be at most `b`, and let their sum be checked
modulo `q > 0`. The check is right for all such figures (a residue sum equal to `s < q` means a sum equal to `s`)
exactly when `n b < q`. -/
theorem no_wrap_iff (n b q : ℕ) (hq : 0 < q) :
    (∀ x : Fin n → ℕ, (∀ i, x i ≤ b) → ∀ s < q, ((∑ i, x i : ℕ) : ZMod q) = (s : ZMod q) → ∑ i, x i = s) ↔
      n * b < q := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨x, hx, hs⟩ := exists_sum_eq b n q (not_lt.1 hn)
    have := h x hx 0 hq (by rw [hs]; simp)
    omega
  · intro h x hx s hs he
    have h1 : ∑ i, x i ≤ n * b := by
      calc _ ≤ ∑ _i : Fin n, b := sum_le_sum fun i _ => hx i
        _ = n * b := by simp
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (h1.trans_lt h), Nat.mod_eq_of_lt hs] at he
    exact he

/-! ### 3. Who can open -/

section Threshold

variable {H : Type*} [Fintype H] [DecidableEq H]

/-- **The opening threshold.** Split the openings among `N` holders so that a set of holders can read exactly when it
has at least `k` members. No `f` holders can read, and the rest can read when any `f` are silent, exactly when `f + 1 ≤
k` and `k ≤ N - f` (written `k + f ≤ N`, so that nothing is cut off at zero). -/
theorem threshold_iff (k f : ℕ) :
    ((∀ T : Finset H, T.card ≤ f → ¬ k ≤ T.card) ∧ (∀ T : Finset H, T.card ≤ f → k ≤ Tᶜ.card)) ↔
      f + 1 ≤ k ∧ k + f ≤ Fintype.card H := by
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : f ≤ Fintype.card H := by
      by_contra hf
      have h3 := h2 univ (by rw [card_univ]; omega)
      have h4 := h1 ∅ (by simp)
      simp at h3 h4
      omega
    obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset H)) (n := f) (by rwa [card_univ])
    have h3 := h1 T hT.le
    have h4 := h2 T hT.le
    rw [card_compl, hT] at h4
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun T hT => by omega, fun T hT => ?_⟩
    rw [card_compl]; omega

/-- **Some threshold serves exactly when `N ≥ 2 f + 1`.** -/
theorem threshold_exists_iff (N f : ℕ) : (∃ k, f + 1 ≤ k ∧ k + f ≤ N) ↔ 2 * f + 1 ≤ N := by
  exact ⟨fun ⟨k, h1, h2⟩ => by omega, fun h => ⟨f + 1, le_rfl, by omega⟩⟩

/-- **No other way of splitting does better.** Let any family of sets of holders be the ones that can read. Some family
that no `f` holders can read, and that the rest can read when any `f` are silent, exists exactly when `N ≥ 2 f + 1`:
with `N ≤ 2 f` the holders split into two sets of at most `f`, and one's silence leaves only the other to read. -/
theorem sharing_exists_iff (f : ℕ) :
    (∃ canRead : Finset H → Prop,
        (∀ T, T.card ≤ f → ¬ canRead T) ∧ (∀ T, T.card ≤ f → canRead Tᶜ)) ↔ 2 * f + 1 ≤ Fintype.card H := by
  constructor
  · rintro ⟨canRead, h1, h2⟩
    by_contra hN
    obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset H)) (n := min f (Fintype.card H))
      (by rw [card_univ]; exact min_le_right _ _)
    refine h1 Tᶜ ?_ (h2 T (by omega))
    rw [card_compl]; omega
  · intro h
    refine ⟨fun T => f + 1 ≤ T.card, (threshold_iff (H := H) (f + 1) f).2 ⟨le_rfl, by omega⟩⟩

/-- **How many can block.** For a threshold `k ≤ N`, the silence of the holders in `T` stops a reading exactly when
`T` has at least `N - k + 1` members. -/
theorem block_iff (k : ℕ) (hkN : k ≤ Fintype.card H) (T : Finset H) :
    ¬ k ≤ Tᶜ.card ↔ Fintype.card H - k + 1 ≤ T.card := by
  have h := card_le_univ T
  rw [card_compl]; omega

/-- **Five signers, two of them captured (Appendix D).** Read `threshold_iff` with the `Q = 5` signers of an entry as
the holders, since only they are sure to hold shares, and `f = 2` of them captured. The one threshold that serves is 3.
-/
theorem worked_five_signers : ∀ k : ℕ, (2 + 1 ≤ k ∧ k + 2 ≤ 5) ↔ k = 3 := by
  intro k; omega

/-- **Seven holders, two of them bad.** The thresholds that serve are 3, 4, and 5. This asks that all seven are sure to
hold shares; one seat that never confirms its share would then block every entry. -/
theorem worked_seven : ∀ k : ℕ, (2 + 1 ≤ k ∧ k + 2 ≤ 7) ↔ k = 3 ∨ k = 4 ∨ k = 5 := by
  intro k; omega

end Threshold

end Veil.HiddenFields
