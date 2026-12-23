/-
veil: release 57, statements of Section S9.11 on what lasts: parts that wear out, chances that depend on the past, the
outside, rows judged at their worst, and what size can bound. PROOFS, 23 December 2026.
The statements are those of statements/WearOut_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.GrowingLevel
import Veil.JoinedLaw
import Veil.JointDraws
import Veil.Review5
import Veil.StockRest

/-!
# Veil.WearOut: what wears out, what the past decides, and what size can bound

Statements of Section S9.11 of the supplement. `μ` is the chance; `F t` is what is known before round (or period) `t`;
`μ⟦A|F t⟧` is the chance of `A` given that. Rounds count from `0`, so the text's period `t ≥ 1` is `t + 1` here.

1. Parts that wear out (after "How long the structure holds"). `Parts`: in period `t` the `N t` parts fail
   independently given the past. `kl θ p` is the relative entropy of two coins. `share_given`: Chernoff's bound given
   the past. (a) `wear_out_le`, `wear_out_schedule`; (b) `few_parts_fail`; (c) `strikes_fail`. The counts of
   operators: `worked_operators`.
2. Rows judged at their worst (after "Judged rows at their worst"): `worst_row_ledger`.
3. Chances that depend on the past (after Proposition 11.13). `Q` is a law of the histories drawn round by round given
   no harm (`DrawnFree`); where a harm is certain there is no such law, and `Q` may be anything there.
   `no_harm_two_ways`, `never_exact`, `not_certain_iff`; `mean_over_free` for `p t` on any space; `tolerance_iff`,
   `tolerance_enough`, `tolerance_needs`; `selection_example`.
4. The outside (after Proposition 11.13): `outside_bound`; `closing_same_draws` and `closing_same_chances`, two
   readings of "if the outside's chances stay as they are"; `outside_reach`.
5. What size can bound (after "What size can bound"). `x` is the text's `x*`, `ν` its `ν̄`. (a) `size_potency`; (b)
   `size_ledger`; (c) `size_attained`; (d) `set_off_total`; (e) `grows_past`, `geometric_root`, and
   `geometric_survives`, for a branching process built from the numbers that the pieces set off (`Branching`, `gen`;
   one exists for every law, `branching_exists`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.WearOut

open JointDraws (IndepGiven HarmChance noneBefore)

/-! ### 1. Parts that wear out (after "How long the structure holds") -/

section Parts

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (definition) The relative entropy of two coins, with chances `θ` and `p`. -/
noncomputable def kl (θ p : ℝ) : ℝ := θ * Real.log (θ / p) + (1 - θ) * Real.log ((1 - θ) / (1 - p))

/-- (helper) It is positive for `0 < p < θ ≤ 1`. -/
theorem kl_pos (θ p : ℝ) (hp : 0 < p) (hpθ : p < θ) (hθ : θ ≤ 1) : 0 < kl θ p := by
  have h0 : 0 < θ := hp.trans hpθ
  have h1 : θ - p < θ * Real.log (θ / p) := by
    have h2 := Real.log_lt_sub_one_of_pos (div_pos hp h0) ((div_lt_one h0).2 hpθ).ne
    rw [← inv_div θ p, Real.log_inv, inv_div] at h2
    have h3 := mul_lt_mul_of_pos_left h2 h0
    have h4 : θ * (p / θ - 1) = p - θ := by field_simp
    linarith
  have h5 : p - θ ≤ (1 - θ) * Real.log ((1 - θ) / (1 - p)) := by
    rcases hθ.eq_or_lt with h | h
    · rw [h]; simp only [sub_self, zero_mul]; linarith
    · have h6 : 0 < 1 - θ := by linarith
      have h7 : 0 < 1 - p := by linarith
      have h2 := Real.log_le_sub_one_of_pos (div_pos h7 h6)
      rw [← inv_div (1 - θ) (1 - p), Real.log_inv, inv_div] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 h6.le
      have h4 : (1 - θ) * ((1 - p) / (1 - θ) - 1) = θ - p := by field_simp; ring
      linarith
  rw [kl]; linarith

/-- (definition) How many of the parts fail. -/
noncomputable def failed {Ω ι : Type*} [Fintype ι] (A : ι → Set Ω) (ω : Ω) : ℝ :=
  ∑ i, (A i).indicator (fun _ => 1) ω

/-- (helper) As many as there are fail exactly when all do. -/
theorem all_of_failed {Ω ι : Type*} [Fintype ι] (A : ι → Set Ω) (ω : Ω) :
    (Fintype.card ι : ℝ) ≤ failed A ω ↔ ∀ i, ω ∈ A i := by
  constructor
  · intro h i
    by_contra hi
    refine absurd h (not_le.2 ?_)
    calc failed A ω < ∑ _i : ι, (1 : ℝ) := by
          refine sum_lt_sum (fun j _ => Set.indicator_le_self' (fun _ _ => zero_le_one) ω) ⟨i, mem_univ i, ?_⟩
          rw [Set.indicator_of_notMem hi]; exact one_pos
      _ = Fintype.card ι := by simp
  · intro h
    rw [failed, sum_congr rfl fun i _ => Set.indicator_of_mem (h i) _]
    simp

/-- (helper) The best factor in Chernoff's bound, and the value it gives. -/
theorem tilt (θ p : ℝ) (hp : 0 < p) (hpθ : p < θ) (hθ : θ < 1) (n : ℕ) :
    1 ≤ θ * (1 - p) / (p * (1 - θ)) ∧
      (1 + (θ * (1 - p) / (p * (1 - θ)) - 1) * p) ^ n / (θ * (1 - p) / (p * (1 - θ))) ^ (θ * n) =
        Real.exp (-(n * kl θ p)) := by
  have h0 : 0 < θ := hp.trans hpθ
  have h1 : 0 < 1 - θ := by linarith
  have h2 : 0 < 1 - p := by linarith
  have hr : 0 < θ * (1 - p) / (p * (1 - θ)) := by positivity
  refine ⟨(one_le_div (by positivity)).2 (by nlinarith), ?_⟩
  have h3 : 1 + (θ * (1 - p) / (p * (1 - θ)) - 1) * p = (1 - p) / (1 - θ) := by field_simp; ring
  rw [h3, ← Real.exp_log (div_pos (pow_pos (div_pos h2 h1) n) (Real.rpow_pos_of_pos hr (θ * n))),
    Real.log_div (pow_pos (div_pos h2 h1) n).ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_pow, Real.log_rpow hr, kl,
    Real.log_div h2.ne' h1.ne', Real.log_div (mul_pos h0 h2).ne' (mul_pos hp h1).ne', Real.log_mul h0.ne' h2.ne',
    Real.log_mul hp.ne' h1.ne', Real.log_div h0.ne' hp.ne', Real.log_div h1.ne' h2.ne']
  congr 1; ring

/-- **Chernoff's bound, given the past (in the proof of (a), on parts that wear out).** Parts that fail independently
given the past, each with chance at most `p`, fail in a share of at least `θ > p` with chance at most
`exp (−n kl(θ, p))`, given the past. Their chances may differ and may depend on the past. -/
theorem share_given {Ω ι : Type*} [Fintype ι] {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hind : IndepGiven m A μ) (p θ : ℝ) (hp : 0 < p)
    (hpθ : p < θ) (hθ : θ ≤ 1) (hle : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω ≤ p) :
    ∀ᵐ ω ∂μ, (μ⟦{ω | θ * Fintype.card ι ≤ failed A ω}|m⟧) ω ≤ Real.exp (-(Fintype.card ι * kl θ p)) := by
  classical
  have hfm : Measurable (failed A) := Finset.measurable_sum _ fun i _ => measurable_const.indicator (hA i)
  have hEm : MeasurableSet {ω | θ * Fintype.card ι ≤ failed A ω} := measurableSet_le measurable_const hfm
  rcases hθ.eq_or_lt with h1 | h1
  · -- all of them
    have h2 : {ω | θ * Fintype.card ι ≤ failed A ω} = ⋂ i ∈ (univ : Finset ι), A i := by
      ext ω; simp only [h1, one_mul, Set.mem_ofPred_eq, all_of_failed, Set.mem_iInter, mem_univ, forall_true_left]
    have h3 : Real.exp (-(Fintype.card ι * kl θ p)) = ∏ _i ∈ (univ : Finset ι), p := by
      rw [prod_const, Finset.card_univ, h1, kl, sub_self, zero_mul, add_zero, one_mul, one_div, Real.log_inv,
        mul_neg, neg_neg,
        mul_comm, Real.exp_mul, Real.exp_log hp, Real.rpow_natCast]
    rw [h2, h3]
    exact JointDraws.joint_given_le hm A hA hind univ (fun _ _ => p) fun i _ => hle i
  · obtain ⟨hr1, hr2⟩ := tilt θ p hp hpθ h1 (Fintype.card ι)
    set r := θ * (1 - p) / (p * (1 - θ)) with hr
    have hr0 : 0 < r := one_pos.trans_le hr1
    set K : ℝ := r ^ (θ * Fintype.card ι) with hK
    have hK0 : 0 < K := Real.rpow_pos_of_pos hr0 _
    set g : Finset ι → Ω → ℝ := fun S => (r - 1) ^ #S • (⋂ i ∈ S, A i).indicator fun _ => (1 : ℝ) with hg
    have hSm : ∀ S : Finset ι, MeasurableSet (⋂ i ∈ S, A i) := fun S => S.measurableSet_biInter fun i _ => hA i
    have hgi : ∀ S ∈ (univ : Finset ι).powerset, Integrable (g S) μ := fun S _ =>
      ((integrable_const (1 : ℝ)).indicator (hSm S)).smul _
    have hsum : ∀ ω, ∑ S ∈ (univ : Finset ι).powerset, g S ω = r ^ failed A ω := by
      intro ω
      have h4 : r ^ failed A ω = ∏ i, (1 + (r - 1) * (A i).indicator (fun _ => (1 : ℝ)) ω) := by
        rw [failed, Real.rpow_sum_of_pos hr0]
        refine prod_congr rfl fun i _ => ?_
        by_cases hi : ω ∈ A i
        · rw [Set.indicator_of_mem hi, Real.rpow_one]; ring
        · rw [Set.indicator_of_notMem hi, Real.rpow_zero]; ring
      rw [h4, prod_one_add]
      refine sum_congr rfl fun S _ => ?_
      rw [prod_mul_distrib, prod_const, hg]
      simp only [Pi.smul_apply, smul_eq_mul]
      congr 1
      by_cases hS : ω ∈ ⋂ i ∈ S, A i
      · rw [Set.indicator_of_mem hS]
        exact (prod_eq_one fun i hi => Set.indicator_of_mem (Set.mem_iInter₂.1 hS i hi) _).symm
      · rw [Set.indicator_of_notMem hS]
        obtain ⟨i, hi, h5⟩ : ∃ i ∈ S, ω ∉ A i := by simpa using hS
        exact (prod_eq_zero hi (Set.indicator_of_notMem h5 _)).symm
    have h6 : (μ⟦{ω | θ * Fintype.card ι ≤ failed A ω}|m⟧) ≤ᵐ[μ] μ[K⁻¹ • ∑ S ∈ (univ : Finset ι).powerset, g S|m] := by
      refine condExp_mono ((integrable_const _).indicator hEm) ((integrable_finsetSum' _ hgi).smul _)
        (Eventually.of_forall fun ω => ?_)
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hsum]
      by_cases h7 : ω ∈ {ω | θ * Fintype.card ι ≤ failed A ω}
      · rw [Set.indicator_of_mem h7, inv_mul_eq_div, one_le_div hK0]
        exact Real.rpow_le_rpow_of_exponent_le hr1 h7
      · rw [Set.indicator_of_notMem h7]; positivity
    have h8 := condExp_smul (μ := μ) K⁻¹ (∑ S ∈ (univ : Finset ι).powerset, g S) m
    have h9 := condExp_finsetSum hgi m
    have h10 : ∀ᵐ ω ∂μ, ∀ S : Finset ι, (μ[g S|m]) ω = (r - 1) ^ #S * ∏ i ∈ S, (μ⟦A i|m⟧) ω := by
      refine ae_all_iff.2 fun S => ?_
      filter_upwards [condExp_smul (μ := μ) ((r - 1) ^ #S) ((⋂ i ∈ S, A i).indicator fun _ => (1 : ℝ)) m,
        hind S] with ω h11 h12
      rw [hg]; simp only
      rw [h11, Pi.smul_apply, h12, smul_eq_mul]
    have h13 : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ (μ⟦A i|m⟧) ω ∧ (μ⟦A i|m⟧) ω ≤ p :=
      ae_all_iff.2 fun i => ((JointDraws.cond_unit hm (A i) (hA i)).and (hle i)).mono fun ω h => ⟨h.1.1, h.2⟩
    filter_upwards [h6, h8, h9, h10, h13] with ω h14 h15 h16 h17 h18
    refine h14.trans ?_
    rw [h15, Pi.smul_apply, h16, Finset.sum_apply, smul_eq_mul, sum_congr rfl fun S _ => h17 S, ← hr2, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hK0.le
    calc ∑ S ∈ (univ : Finset ι).powerset, (r - 1) ^ #S * ∏ i ∈ S, (μ⟦A i|m⟧) ω
        = ∏ i, (1 + (r - 1) * (μ⟦A i|m⟧) ω) := by
          rw [prod_one_add]
          exact sum_congr rfl fun S _ => by rw [prod_mul_distrib, prod_const]
      _ ≤ ∏ _i : ι, (1 + (r - 1) * p) := by
          refine prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
          · have := mul_nonneg (sub_nonneg.2 hr1) (h18 i).1; linarith
          · have := mul_le_mul_of_nonneg_left (h18 i).2 (sub_nonneg.2 hr1); linarith
      _ = (1 + (r - 1) * p) ^ Fintype.card ι := by rw [prod_const, Finset.card_univ]

/-- (definition) In period `t` the structure has `N t` parts. `A t i` is that part `i` fails in it, which is known
after the period; given what is known before the period the failures are independent. All parts are replaced at its
end, so nothing carries over but what is known. -/
structure Parts (μ : Measure Ω) (F : Filtration ℕ mΩ) (N : ℕ → ℕ) (A : (t : ℕ) → Fin (N t) → Set Ω) : Prop where
  known : ∀ t i, MeasurableSet[F (t + 1)] (A t i)
  indep : ∀ t, IndepGiven (F t) (A t) μ

/-- (helper) A bound given the past is a bound. -/
theorem chance_le_of_given {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (E : Set Ω) (hE : MeasurableSet E) (c : ℝ) (h : ∀ᵐ ω ∂μ, (μ⟦E|m⟧) ω ≤ c) :
    μ E ≤ ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := JointDraws.integral_cond (μ := μ) hm E hE
  change μ.real E ≤ c
  rw [← h1]
  calc ∫ ω, (μ⟦E|m⟧) ω ∂μ ≤ ∫ _ω, c ∂μ := integral_mono_ae integrable_condExp (integrable_const c) h
    _ = c := by simp

/-- **Parts that wear out, (a): the chance of ever failing.** In period `t` a common cause, `C t`, strikes with chance
at most `c t` given the past; the parts fail independently given the past, each with chance at most `p`; and apart
from the common cause the structure fails, `S t`, only if at least the share `θ > p` of them do. Then it ever fails
with chance at most `∑ c t + ∑ exp (−N t kl(θ, p))`. -/
theorem wear_out_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (N : ℕ → ℕ) (A : (t : ℕ) → Fin (N t) → Set Ω)
    (hA : Parts μ F N A) (C S : ℕ → Set Ω) (hC : ∀ t, MeasurableSet (C t)) (p θ : ℝ) (hp : 0 < p) (hpθ : p < θ)
    (hθ : θ ≤ 1) (hle : ∀ t i, ∀ᵐ ω ∂μ, (μ⟦A t i|F t⟧) ω ≤ p) (c : ℕ → ℝ) (hc : ∀ t, ∀ᵐ ω ∂μ, (μ⟦C t|F t⟧) ω ≤ c t)
    (hS : ∀ t, S t ⊆ C t ∪ {ω | θ * N t ≤ failed (A t) ω}) :
    μ (⋃ t, S t) ≤ ∑' t, ENNReal.ofReal (c t) + ∑' t, ENNReal.ofReal (Real.exp (-(N t * kl θ p))) := by
  rw [← tsum_add]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun t => ?_)
  refine (measure_mono (hS t)).trans ((measure_union_le _ _).trans (add_le_add ?_ ?_))
  · exact chance_le_of_given (F.le t) _ (hC t) _ (hc t)
  · have hAm : ∀ i, MeasurableSet (A t i) := fun i => F.le _ _ (hA.known t i)
    have h1 := share_given (F.le t) (A t) hAm (hA.indep t) p θ hp hpθ hθ (hle t)
    rw [Fintype.card_fin] at h1
    exact chance_le_of_given (F.le t) _ (measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ => measurable_const.indicator (hAm i))) _ h1

/-- (helper) `∑ ε / (t (t + 1)) = ε`, over `t ≥ 1`. -/
theorem split_allowance (ε : ℝ) (hε : 0 ≤ ε) :
    ∑' t : ℕ, ENNReal.ofReal (ε / ((t + 1) * (t + 2))) = ENNReal.ofReal ε := by
  have h1 : HasSum (fun t : ℕ => ε / ((t + 1) * (t + 2))) ε := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun t => by positivity]
    have h2 : ∀ n : ℕ, ∑ t ∈ range n, ε / (((t : ℝ) + 1) * (t + 2)) = ε - ε * (1 / ((n : ℝ) + 1)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring
    simp_rw [h2]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε |>.const_sub ε
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => by positivity) h1.summable, h1.tsum_eq]

/-- **Parts that wear out, (a): numbers that suffice for all time.** With `N t ≥ ln((t + 1)(t + 2) / ε') / kl(θ, p)`
parts in period `t`, which grows like `ln t`, the structure ever fails with chance at most `∑ c t + ε'`. (Periods
count from `0`; the text's `t (t + 1)` counts them from `1`.) -/
theorem wear_out_schedule [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (N : ℕ → ℕ)
    (A : (t : ℕ) → Fin (N t) → Set Ω) (hA : Parts μ F N A) (C S : ℕ → Set Ω) (hC : ∀ t, MeasurableSet (C t))
    (p θ : ℝ) (hp : 0 < p) (hpθ : p < θ) (hθ : θ ≤ 1) (hle : ∀ t i, ∀ᵐ ω ∂μ, (μ⟦A t i|F t⟧) ω ≤ p) (c : ℕ → ℝ)
    (hc : ∀ t, ∀ᵐ ω ∂μ, (μ⟦C t|F t⟧) ω ≤ c t) (hS : ∀ t, S t ⊆ C t ∪ {ω | θ * N t ≤ failed (A t) ω}) (ε : ℝ)
    (hε : 0 < ε) (hN : ∀ t : ℕ, Real.log ((t + 1) * (t + 2) / ε) / kl θ p ≤ N t) :
    μ (⋃ t, S t) ≤ ∑' t, ENNReal.ofReal (c t) + ENNReal.ofReal ε := by
  refine (wear_out_le F N A hA C S hC p θ hp hpθ hθ hle c hc hS).trans (add_le_add le_rfl ?_)
  rw [← split_allowance ε hε.le]
  refine tsum_le_tsum fun t => ENNReal.ofReal_le_ofReal ?_
  have h1 : 0 < ((t : ℝ) + 1) * (t + 2) / ε := by positivity
  calc Real.exp (-(N t * kl θ p)) ≤ Real.exp (-Real.log ((t + 1) * (t + 2) / ε)) :=
        Real.exp_le_exp.2 (neg_le_neg ((div_le_iff₀ (kl_pos θ p hp hpθ hθ)).1 (hN t)))
    _ = ε / ((t + 1) * (t + 2)) := by rw [Real.exp_neg, Real.exp_log h1, inv_div]

/-- **Parts that wear out, (c): a common cause.** If the common cause strikes with chance at least `c t` given every
past, and the `c t` have an infinite sum, the structure almost surely fails, and in infinitely many periods if it is
rebuilt each time, whatever the number of parts. -/
theorem strikes_fail [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (C S : ℕ → Set Ω)
    (hC : ∀ t, MeasurableSet[F (t + 1)] (C t)) (hCS : ∀ t, C t ⊆ S t) (c : ℕ → ℝ) (hc0 : ∀ t, 0 ≤ c t)
    (hc : ∀ t, ∀ᵐ ω ∂μ, c t ≤ (μ⟦C t|F t⟧) ω) (hsum : ¬ Summable c) : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, ω ∈ S t := by
  filter_upwards [GrowingLevel.block_lemma F C hC c hc0 hsum hc] with ω h
  exact h.mono fun t ht => hCS t ht

/-- **Parts that wear out, (b): too few parts.** If given the past the parts fail independently, each with chance at
least `p > 0`, and the structure fails when all do, it almost surely fails, in infinitely many periods, if `N t ≤ B`
for all `t`, or if `N t ≤ c ln t` from some period on with `c ln(1/p) ≤ 1`. -/
theorem few_parts_fail [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (N : ℕ → ℕ)
    (A : (t : ℕ) → Fin (N t) → Set Ω) (hA : Parts μ F N A) (S : ℕ → Set Ω) (hS : ∀ t, ⋂ i, A t i ⊆ S t) (p : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1) (hge : ∀ t i, ∀ᵐ ω ∂μ, p ≤ (μ⟦A t i|F t⟧) ω)
    (hN : (∃ B : ℕ, ∀ t, N t ≤ B) ∨ ∃ c : ℝ, c * Real.log (1 / p) ≤ 1 ∧ ∀ᶠ t : ℕ in atTop, N t ≤ c * Real.log t) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, ω ∈ S t := by
  refine strikes_fail F (fun t => ⋂ i, A t i) S (fun t => MeasurableSet.iInter fun i => hA.known t i) hS
    (fun t => p ^ N t) (fun t => (pow_pos hp _).le) (fun t => ?_) ?_
  · have h1 := hA.indep t univ
    have h2 : (⋂ i ∈ (univ : Finset (Fin (N t))), A t i) = ⋂ i, A t i := by simp
    rw [h2] at h1
    filter_upwards [h1, ae_all_iff.2 (hge t)] with ω h3 h4
    rw [h3]
    calc p ^ N t = ∏ _i : Fin (N t), p := by simp
      _ ≤ _ := prod_le_prod₀ (fun i _ => hp.le) fun i _ => h4 i
  · rcases hN with ⟨B, hB⟩ | ⟨c, hc, h1⟩
    · intro h
      have h2 := h.tendsto_atTop_zero.eventually (gt_mem_nhds (pow_pos hp B))
      obtain ⟨t, ht⟩ := h2.exists
      exact absurd ht (not_lt.2 (pow_le_pow_of_le_one hp.le hp1 (hB t)))
    · intro h
      refine Real.not_summable_one_div_natCast (Summable.of_norm_bounded_eventually_nat h ?_)
      filter_upwards [h1, eventually_ge_atTop 1] with t h2 h3
      have h4 : (0 : ℝ) < t := by exact_mod_cast h3
      have h5 : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast h3)
      have h6 : 0 ≤ Real.log (1 / p) := Real.log_nonneg ((one_le_div hp).2 hp1)
      rw [Real.norm_of_nonneg (by positivity)]
      have h7 : p ^ N t = Real.exp (-(N t * Real.log (1 / p))) := by
        rw [one_div, Real.log_inv, mul_neg, neg_neg, mul_comm, Real.exp_mul, Real.exp_log hp, Real.rpow_natCast]
      have h8 : 1 / (t : ℝ) = Real.exp (-Real.log t) := by rw [Real.exp_neg, Real.exp_log h4, one_div]
      rw [h7, h8]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      calc N t * Real.log (1 / p) ≤ c * Real.log t * Real.log (1 / p) := mul_le_mul_of_nonneg_right h2 h6
        _ = c * Real.log (1 / p) * Real.log t := by ring
        _ ≤ 1 * Real.log t := mul_le_mul_of_nonneg_right hc h5
        _ = Real.log t := one_mul _

end Parts

section Operators
/-- (definition) The chance that at least a third of `n` operators fail, each apart with chance `0.067`, as a whole
number over `1000 ^ n`. -/
def thirdFail (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), if n ≤ 3 * k then n.factorial / (k.factorial * (n - k).factorial) * 67 ^ k * 933 ^ (n - k) else 0

/-- (helper) It is that chance: the number that fail has Mathlib's law `binomial n p`. -/
theorem third_fail_chance (p : unitInterval) (hp : (p : ℝ) = 67 / 1000) (n : ℕ) :
    (binomial n p).real {k | n ≤ 3 * k} = thirdFail n / 1000 ^ n := by
  have h1 : ∀ᵐ k ∂(binomial n p), k ≤ n := ae_le_of_hasLaw_binomial (X := id) (HasLaw.id)
  have h2 : (binomial n p).real {k | n ≤ 3 * k} =
      (binomial n p).real ((range (n + 1)).filter fun k => n ≤ 3 * k : Finset ℕ) := by
    refine measureReal_congr ?_
    filter_upwards [h1] with k hk
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact Finset.mem_coe.2 (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hk), h⟩)
    · exact (mem_filter.1 (Finset.mem_coe.1 h)).2
  rw [h2, ← sum_measureReal_singleton, sum_filter, thirdFail, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun k hk => ?_
  have h3 : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  by_cases h : n ≤ 3 * k
  · rw [ite_eq_left h, ite_eq_left h, binomial_real_singleton, hp, Nat.choose_eq_factorial_div_factorial h3]
    have h4 : (1000 : ℝ) ^ n = 1000 ^ k * 1000 ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' h3]
    have h5 : (1 - 67 / 1000 : ℝ) = 933 / 1000 := by norm_num
    rw [h4, h5, div_pow, div_pow]
    push_cast
    field_simp
  · rw [ite_eq_right h, ite_eq_right h, Nat.cast_zero, zero_div]

/-- **The counts of operators (after "How long the structure holds", on parts that wear out).** At `θ = 1/3`,
`p = 0.067` and `ε' = 1/2000`: with `22`, `34`, `46`, `76` and `106` operators in years `1`, `10`, `100`, `10 ^ 4` and
`10 ^ 6`, the chance that a third or more of them fail in year `t` is at most `ε' / (t (t + 1))`, and with one
operator fewer it is above that. -/
theorem worked_operators (p : unitInterval) (hp : (p : ℝ) = 67 / 1000) :
    ∀ q ∈ ([(1, 22), (10, 34), (100, 46), (10 ^ 4, 76), (10 ^ 6, 106)] : List (ℕ × ℕ)),
      (binomial q.2 p).real {k | q.2 ≤ 3 * k} ≤ 1 / 2000 / (q.1 * (q.1 + 1)) ∧
        1 / 2000 / (q.1 * (q.1 + 1)) < (binomial (q.2 - 1) p).real {k | q.2 - 1 ≤ 3 * k} := by
  have h1 : ∀ q ∈ ([(1, 22), (10, 34), (100, 46), (10 ^ 4, 76), (10 ^ 6, 106)] : List (ℕ × ℕ)), 0 < q.1 ∧
      thirdFail q.2 * (2000 * (q.1 * (q.1 + 1))) ≤ 1000 ^ q.2 ∧
      1000 ^ (q.2 - 1) < thirdFail (q.2 - 1) * (2000 * (q.1 * (q.1 + 1))) := by decide +kernel
  intro q hq
  obtain ⟨h2, h3, h4⟩ := h1 q hq
  have h5 : (0 : ℝ) < q.1 := by exact_mod_cast h2
  rw [third_fail_chance p hp, third_fail_chance p hp, div_div, div_le_div_iff₀ (by positivity) (by positivity),
    div_lt_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
end Operators

/-! ### 2. Rows judged at their worst -/

section Ledger
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
/-- **Judged rows at their worst: no certificate is used.** `γ` is a potency read at the scale of everything that a
round admits. While the structure holds (off the event `B`, of chance at most `δ`), a round that admits the exposure
`E t` harms with chance at most `γ E t`, given what the bottleneck has observed. If the charges `γ E t` sum to at most
`L` on every path, a severe harm ever comes with chance at most `L + δ`. -/
theorem worst_row_ledger [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H : ℕ → Set Ω)
    (hH : ∀ t, MeasurableSet (H t)) (B : Set Ω) (hB : MeasurableSet B) (δ : ℝ) (hδ : μ.real B ≤ δ) (γ : ℝ)
    (E : ℕ → Ω → ℝ) (hround : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t \ B|F t⟧) ω ≤ γ * E t ω) (L : ℝ)
    (hL : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, γ * E t ω ≤ L) : μ.real (⋃ t, H t) ≤ L + δ := by
  have h0 : ∀ T, ∑ t ∈ range T, μ.real (H t \ B) ≤ L := by
    intro T
    have h1 : ∀ t ∈ range T, Integrable (μ⟦H t \ B|F t⟧) μ := fun t _ => integrable_condExp
    calc ∑ t ∈ range T, μ.real (H t \ B) = ∑ t ∈ range T, ∫ ω, (μ⟦H t \ B|F t⟧) ω ∂μ :=
          sum_congr rfl fun t _ => (JointDraws.integral_cond (F.le t) _ ((hH t).diff hB)).symm
      _ = ∫ ω, ∑ t ∈ range T, (μ⟦H t \ B|F t⟧) ω ∂μ := (integral_finsetSum _ h1).symm
      _ ≤ ∫ _ω, L ∂μ := by
          refine integral_mono_ae (integrable_finsetSum _ h1) (integrable_const L) ?_
          filter_upwards [ae_all_iff.2 hround, hL] with ω h2 h3
          exact (sum_le_sum fun t _ => h2 t).trans (h3 T)
      _ = L := by simp
  have hL0 : 0 ≤ L := by simpa using h0 0
  have h1 : μ (⋃ t, H t \ B) ≤ ENNReal.ofReal L := by
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_of_sum_range_le fun T => ?_)
    have h2 : ∀ t ∈ range T, μ (H t \ B) = ENNReal.ofReal (μ.real (H t \ B)) := fun t _ =>
      (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    rw [sum_congr rfl h2, ← ENNReal.ofReal_sum_of_nonneg fun t _ => measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (h0 T)
  have h2 : (⋃ t, H t) ⊆ (⋃ t, H t \ B) ∪ B := by
    intro ω hω
    obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hω
    by_cases h : ω ∈ B
    · exact Or.inr h
    · exact Or.inl (Set.mem_iUnion.2 ⟨t, ht, h⟩)
  calc μ.real (⋃ t, H t) ≤ μ.real (⋃ t, H t \ B) + μ.real B := (measureReal_mono h2).trans (measureReal_union_le _ _)
    _ ≤ L + δ := add_le_add (ENNReal.toReal_le_of_le_ofReal hL0 h1) hδ
end Ledger

/-! ### 3. Chances that depend on the past (after Proposition 11.13) -/

section ExactLaw

open JoinedLaw

variable {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)] (κ : (n : ℕ) → Kernel (Past E n) (E (n + 1)))
  [∀ n, IsMarkovKernel (κ n)] (H : (n : ℕ) → Set (Past E n × E (n + 1)))

/-- (definition) `Q` draws every round as before, but given no harm in it, wherever a harm is not certain. After a
history that makes the harm certain there is no such law, and `Q` may draw anything. -/
def DrawnFree (Q : (n : ℕ) → Kernel (Past E n) (E (n + 1))) : Prop :=
  ∀ n z, harmChance κ H n z < 1 → Q n z = ProbabilityTheory.cond (κ n z) {y | (z, y) ∉ H n}

/-- (helper) There is such a `Q`, for every law of the rounds. -/
theorem drawnFree_exists (hH : ∀ n, MeasurableSet (H n)) :
    ∃ Q : (n : ℕ) → Kernel (Past E n) (E (n + 1)), (∀ n, IsMarkovKernel (Q n)) ∧ DrawnFree κ H Q := by
  classical
  have hm : ∀ n, Measurable fun z => ProbabilityTheory.cond (κ n z) {y | (z, y) ∉ H n} := by
    intro n
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h : ∀ z, ProbabilityTheory.cond (κ n z) {y | (z, y) ∉ H n} s
        = (κ n z (Prod.mk z ⁻¹' (H n)ᶜ))⁻¹ * κ n z (Prod.mk z ⁻¹' ((H n)ᶜ ∩ Prod.snd ⁻¹' s)) := fun z =>
      ProbabilityTheory.cond_apply (measurable_prodMk_left (hH n).compl) _ _
    simp_rw [h]
    exact (Kernel.measurable_kernel_prodMk_left (hH n).compl).inv.mul
      (Kernel.measurable_kernel_prodMk_left ((hH n).compl.inter (measurable_snd hs)))
  have hs : ∀ n, MeasurableSet {z | harmChance κ H n z < 1} := fun n =>
    measurableSet_lt (measurable_harmChance κ H hH n) measurable_const
  refine ⟨fun n => Kernel.piecewise (hs n) ⟨_, hm n⟩ (κ n), fun n => ⟨fun z => ?_⟩, fun n z hz => ?_⟩
  · rw [Kernel.piecewise_apply]
    split_ifs with h
    · refine cond_isProbabilityMeasure ?_
      rw [one_sub_harmChance κ H hH]
      exact (tsub_pos_of_lt h).ne'
    · infer_instance
  · rw [Kernel.piecewise_apply, ite_eq_left (show z ∈ {z | harmChance κ H n z < 1} from hz)]
    rfl

variable (Q : (n : ℕ) → Kernel (Past E n) (E (n + 1)))

/-- (helper) One round under `Q`, times the chance of no harm in it, is that round on the harmless outcomes. -/
theorem free_lintegral (hH : ∀ n, MeasurableSet (H n)) (hQ : DrawnFree κ H Q) (n : ℕ) (z : Past E n)
    (g : E (n + 1) → ℝ≥0∞) :
    (1 - harmChance κ H n z) * ∫⁻ y, g y ∂(Q n z) = ∫⁻ y in {y | (z, y) ∉ H n}, g y ∂(κ n z) := by
  rcases lt_or_ge (harmChance κ H n z) 1 with h1 | h1
  · have h2 : Q n z = (κ n z {y | (z, y) ∉ H n})⁻¹ • (κ n z).restrict {y | (z, y) ∉ H n} := hQ n z h1
    rw [h2, lintegral_smul_measure, one_sub_harmChance κ H hH, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel,
      one_mul]
    · exact (tsub_pos_of_lt h1).ne'
    · exact (tsub_le_self.trans_lt ENNReal.one_lt_top).ne
  · have h2 : κ n z {y | (z, y) ∉ H n} = 0 := by rw [one_sub_harmChance κ H hH, tsub_eq_zero_of_le h1]
    rw [tsub_eq_zero_of_le h1, zero_mul, Measure.restrict_eq_zero.2 h2, lintegral_zero_measure]

variable [∀ n, IsMarkovKernel (Q n)]

/-- (helper) The change of law up to round `T`. -/
theorem free_change_of_law (hH : ∀ n, MeasurableSet (H n)) (hQ : DrawnFree κ H Q) (x₀ : Past E 0) :
    ∀ (T : ℕ) (f : Past E T → ℝ≥0∞), Measurable f →
      ∫⁻ ω, (quiet H T).indicator f (past T ω) ∂(Kernel.traj κ 0 x₀)
        = ∫⁻ ω, survival κ H T (past T ω) * f (past T ω) ∂(Kernel.traj Q 0 x₀) := by
  intro T
  induction T with
  | zero =>
    intro f hf
    have h2 : quiet H 0 = Set.univ := Set.eq_univ_of_forall fun z n h => absurd h (Nat.not_lt_zero n)
    have h3 : ∀ z, survival κ H 0 z = 1 := fun z => by simp [survival]
    simp_rw [h2, h3, Set.indicator_univ, one_mul]
    rw [← lintegral_map hf (Preorder.measurable_frestrictLe 0),
      ← lintegral_map hf (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe_apply,
      Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.partialTraj_self]
  | succ T ih =>
    intro f hf
    have hfg : Measurable fun a : Past E T × E (T + 1) => f (glue T a) := hf.comp (measurable_glue T)
    set g : Past E T → ℝ≥0∞ := fun z => ∫⁻ y, (H T)ᶜ.indicator (fun a => f (glue T a)) (z, y) ∂(κ T z) with hg
    have hgm : Measurable g := (hfg.indicator (hH T).compl).lintegral_kernel_prod_right'
    have hq : ∀ ω : (n : ℕ) → E n, past (T + 1) ω ∈ quiet H (T + 1) ↔
        past T ω ∈ quiet H T ∧ (past T ω, ω (T + 1)) ∉ H T := by
      intro ω
      constructor
      · intro h
        exact ⟨fun n hn => h n (Nat.lt_succ_of_lt hn), h T (Nat.lt_succ_self T)⟩
      · rintro ⟨h, h'⟩ n hn
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h2 | rfl
        · exact h n h2
        · exact h'
    calc ∫⁻ ω, (quiet H (T + 1)).indicator f (past (T + 1) ω) ∂(Kernel.traj κ 0 x₀)
        = ∫⁻ ω, (fun a : Past E T × E (T + 1) => (quiet H T).indicator (fun _ => 1) a.1 *
            (H T)ᶜ.indicator (fun a => f (glue T a)) a) (past T ω, ω (T + 1)) ∂(Kernel.traj κ 0 x₀) := by
          refine lintegral_congr fun ω => ?_
          classical
          simp only [Set.indicator_apply, hq ω, glue_past, Set.mem_compl_iff]
          by_cases h2 : past T ω ∈ quiet H T <;> by_cases h3 : (past T ω, ω (T + 1)) ∈ H T <;> simp [h2, h3]
      _ = ∫⁻ ω, (quiet H T).indicator g (past T ω) ∂(Kernel.traj κ 0 x₀) := by
          refine (lintegral_next κ x₀ T (fun a => (quiet H T).indicator (fun _ => 1) a.1 *
            (H T)ᶜ.indicator (fun a => f (glue T a)) a) (((measurable_const.indicator
              (measurableSet_quiet H hH T)).comp measurable_fst).mul (hfg.indicator (hH T).compl))).trans ?_
          refine lintegral_congr fun ω => ?_
          have h2 : Measurable fun y => (H T)ᶜ.indicator (fun a => f (glue T a)) (past T ω, y) :=
            (hfg.indicator (hH T).compl).comp measurable_prodMk_left
          simp only
          rw [lintegral_const_mul _ h2]
          by_cases h3 : past T ω ∈ quiet H T <;> simp [h3, hg]
      _ = ∫⁻ ω, survival κ H T (past T ω) * g (past T ω) ∂(Kernel.traj Q 0 x₀) := ih g hgm
      _ = ∫⁻ ω, (fun a : Past E T × E (T + 1) => survival κ H T a.1 * (1 - harmChance κ H T a.1) * f (glue T a))
            (past T ω, ω (T + 1)) ∂(Kernel.traj Q 0 x₀) := by
          refine Eq.trans ?_ (lintegral_next Q x₀ T
            (fun a => survival κ H T a.1 * (1 - harmChance κ H T a.1) * f (glue T a))
            ((((measurable_survival κ H hH T).comp measurable_fst).mul
              (measurable_const.sub ((measurable_harmChance κ H hH T).comp measurable_fst))).mul hfg)).symm
          refine lintegral_congr fun ω => ?_
          have h2 : Measurable fun y => f (glue T (past T ω, y)) := hfg.comp measurable_prodMk_left
          simp only
          rw [lintegral_const_mul _ h2, mul_assoc, free_lintegral κ H Q hH hQ T (past T ω)]
          congr 1
          simp only [hg]
          have h3 : MeasurableSet {y | (past T ω, y) ∉ H T} := measurable_prodMk_left (hH T).compl
          rw [← lintegral_indicator h3]
          rfl
      _ = ∫⁻ ω, survival κ H (T + 1) (past (T + 1) ω) * f (past (T + 1) ω) ∂(Kernel.traj Q 0 x₀) := by
          refine lintegral_congr fun ω => ?_
          simp only [survival_past, prod_range_succ, glue_past]

/-- (definition) The harm comes in round `n`: what the round brings is, after the past, one of the pairs in `H n`. -/
def harmAt (n : ℕ) : Set ((n : ℕ) → E n) := {ω | (past n ω, ω (n + 1)) ∈ H n}

omit [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (Q n)] in
/-- (helper) The harm of a round is an event. -/
theorem harmAt_meas (hH : ∀ n, MeasurableSet (H n)) (n : ℕ) : MeasurableSet (harmAt H n) := by
  exact ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply _)) (hH n)

/-- **No harm in `T` rounds, two ways (after Proposition 11.13).** Rounds are drawn from laws `κ` that depend on the
whole past in any way. `h t` (`harmChance`) is the chance of a harm in round `t` given the history, `Q` the law of the
histories drawn given no harm, and `p t` the chance of a harm in round `t` given none before. Then the chance of no
harm in `T` rounds is the mean of `∏ (1 − h t)` under `Q`, and it is `∏ (1 − p t)`; and `p t` is the mean of `h t`
over the histories still free of harm (the last line, multiplied by their chance). `h t = 1` is allowed. -/
theorem no_harm_two_ways (hH : ∀ n, MeasurableSet (H n)) (hQ : DrawnFree κ H Q) (x₀ : Past E 0) (p : ℕ → ℝ)
    (hp : HarmChance (Kernel.traj κ 0 x₀) (harmAt H) p) (T : ℕ) :
    Kernel.traj κ 0 x₀ (noneBefore (harmAt H) T)
        = ∫⁻ ω, ∏ n ∈ range T, (1 - harmChance κ H n (past n ω)) ∂(Kernel.traj Q 0 x₀) ∧
      (Kernel.traj κ 0 x₀).real (noneBefore (harmAt H) T) = ∏ t ∈ range T, (1 - p t) ∧
      ENNReal.ofReal (p T) * Kernel.traj κ 0 x₀ (noneBefore (harmAt H) T)
        = ∫⁻ ω in noneBefore (harmAt H) T, harmChance κ H T (past T ω) ∂(Kernel.traj κ 0 x₀) := by
  have hN : ∀ T, noneBefore (harmAt H) T = past T ⁻¹' quiet H T := by
    intro T; ext ω
    simp only [noneBefore, harmAt, Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨fun h n hn => h n hn, fun h n hn => h n hn⟩
  have hqm : MeasurableSet (past (E := E) T ⁻¹' quiet H T) :=
    Preorder.measurable_frestrictLe T (measurableSet_quiet H hH T)
  refine ⟨?_, JointDraws.chain_rule _ (harmAt_meas H hH) p hp T, ?_⟩
  · have h1 := free_change_of_law κ H Q hH hQ x₀ T (fun _ => 1) measurable_const
    simp only [mul_one, survival_past] at h1
    rw [← h1, hN, ← lintegral_indicator_one hqm]
    rfl
  · have h2 := JointDraws.harmChance_step (μ := Kernel.traj κ 0 x₀) (harmAt H) (harmAt_meas H hH) p hp T
    have h3 : 0 ≤ p T ∨ Kernel.traj κ 0 x₀ (noneBefore (harmAt H) T) = 0 := by
      by_cases h : Kernel.traj κ 0 x₀ (noneBefore (harmAt H) T) = 0
      · exact Or.inr h
      · left; rw [hp T h]; exact measureReal_nonneg
    have h4 : ENNReal.ofReal (p T) * Kernel.traj κ 0 x₀ (noneBefore (harmAt H) T)
        = Kernel.traj κ 0 x₀ (harmAt H T ∩ noneBefore (harmAt H) T) := by
      rcases h3 with h3 | h3
      · rw [← ENNReal.ofReal_toReal (measure_ne_top (Kernel.traj κ 0 x₀) (harmAt H T ∩ noneBefore (harmAt H) T))]
        rw [← ENNReal.ofReal_toReal (measure_ne_top (Kernel.traj κ 0 x₀) (noneBefore (harmAt H) T)),
          ← ENNReal.ofReal_mul h3]
        exact congrArg _ h2.symm
      · rw [h3, mul_zero, measure_mono_null Set.inter_subset_right h3]
    rw [h4, hN, ← lintegral_indicator hqm]
    have h5 := lintegral_next κ x₀ T (fun a => (quiet H T).indicator (fun _ => 1) a.1 * (H T).indicator (fun _ => 1) a)
      (((measurable_const.indicator (measurableSet_quiet H hH T)).comp measurable_fst).mul
        (measurable_const.indicator (hH T)))
    have h6 : ∀ ω : (n : ℕ) → E n, (quiet H T).indicator (fun _ => (1 : ℝ≥0∞)) (past T ω) *
        (H T).indicator (fun _ => 1) (past T ω, ω (T + 1)) =
          (harmAt H T ∩ past T ⁻¹' quiet H T).indicator 1 ω := by
      intro ω
      classical
      simp only [Set.indicator_apply, harmAt, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Pi.one_apply]
      by_cases h7 : past T ω ∈ quiet H T <;> by_cases h8 : (past T ω, ω (T + 1)) ∈ H T <;> simp [h7, h8]
    rw [← lintegral_indicator_one ((harmAt_meas H hH T).inter hqm), ← lintegral_congr h6, h5]
    refine lintegral_congr fun ω => ?_
    have h9 : Measurable fun y => (H T).indicator (fun _ => (1 : ℝ≥0∞)) (past T ω, y) :=
      (measurable_const.indicator (hH T)).comp measurable_prodMk_left
    simp only
    rw [lintegral_const_mul _ h9]
    have h10 : ∫⁻ y, (H T).indicator (fun _ => (1 : ℝ≥0∞)) (past T ω, y) ∂(κ T (past T ω)) =
        harmChance κ H T (past T ω) := by
      exact lintegral_indicator_one (μ := κ T (past T ω))
        (show MeasurableSet {y | (past T ω, y) ∈ H T} from measurable_prodMk_left (hH T))
    rw [h10]
    by_cases h7 : past T ω ∈ quiet H T
    · rw [Set.indicator_of_mem h7, one_mul, Set.indicator_of_mem (show ω ∈ past T ⁻¹' quiet H T from h7)]
    · rw [Set.indicator_of_notMem h7, zero_mul, Set.indicator_of_notMem (show ω ∉ past T ⁻¹' quiet H T from h7)]

/-- **No harm ever (after Proposition 11.13).** Its chance is the mean, under `Q`, of the infinite product of the
`1 − h t`. -/
theorem never_exact (hH : ∀ n, MeasurableSet (H n)) (hQ : DrawnFree κ H Q) (x₀ : Past E 0) :
    Kernel.traj κ 0 x₀ {ω | ∀ n, ω ∉ harmAt H n}
      = ∫⁻ ω, ⨅ T, ∏ n ∈ range T, (1 - harmChance κ H n (past n ω)) ∂(Kernel.traj Q 0 x₀) := by
  have h2 : {ω : (n : ℕ) → E n | ∀ n, ω ∉ harmAt H n} = ⋂ T, past T ⁻¹' quiet H T := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h T n _ => h n, fun h n => h (n + 1) n (Nat.lt_succ_self n)⟩
  have h3 : ∀ T, MeasurableSet (past (E := E) T ⁻¹' quiet H T) := fun T =>
    Preorder.measurable_frestrictLe T (measurableSet_quiet H hH T)
  have h4 : Antitone fun T => past (E := E) T ⁻¹' quiet H T := fun S T hST ω hω n hn => hω n (hn.trans_le hST)
  have h5 : ∀ T, Kernel.traj κ 0 x₀ (past T ⁻¹' quiet H T)
      = ∫⁻ ω, ∏ n ∈ range T, (1 - harmChance κ H n (past n ω)) ∂(Kernel.traj Q 0 x₀) := by
    intro T
    have h6 := free_change_of_law κ H Q hH hQ x₀ T (fun _ => 1) measurable_const
    simp only [mul_one, survival_past] at h6
    rw [← h6, ← lintegral_indicator_one (h3 T)]
    rfl
  rw [h2, h4.measure_iInter (fun T => (h3 T).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩, lintegral_iInf]
  · exact iInf_congr h5
  · intro T
    refine Finset.measurable_prod _ fun n _ => measurable_const.sub ?_
    exact (measurable_harmChance κ H hH n).comp (Preorder.measurable_frestrictLe n)
  · intro S T hST ω
    exact prod_le_prod_of_subset_of_le_one (range_mono hST) fun _ _ _ => tsub_le_self
  · simp

/-- **When a harm is not certain (after Proposition 11.13).** Exactly when, with positive chance under `Q`, the `h t`
have a finite sum and every one is below one. (`JoinedLaw.harm_certain_iff` had the case in which no history makes a
harm certain.) -/
theorem not_certain_iff (hH : ∀ n, MeasurableSet (H n)) (hQ : DrawnFree κ H Q) (x₀ : Past E 0) :
    (¬ ∀ᵐ ω ∂(Kernel.traj κ 0 x₀), ∃ n, ω ∈ harmAt H n) ↔
      0 < Kernel.traj Q 0 x₀ {ω | ∑' n, harmChance κ H n (past n ω) ≠ ⊤ ∧ ∀ n, harmChance κ H n (past n ω) < 1} := by
  have h2 : {ω : (n : ℕ) → E n | ¬ ∃ n, ω ∈ harmAt H n} = {ω | ∀ n, ω ∉ harmAt H n} := by ext ω; simp
  have h3 : Measurable fun ω : (n : ℕ) → E n => ⨅ T, ∏ n ∈ range T, (1 - harmChance κ H n (past n ω)) := by
    refine Measurable.iInf fun T => Finset.measurable_prod _ fun n _ => measurable_const.sub ?_
    exact (measurable_harmChance κ H hH n).comp (Preorder.measurable_frestrictLe n)
  rw [ae_iff, h2, never_exact κ H Q hH hQ x₀, lintegral_eq_zero_iff h3, pos_iff_ne_zero, not_iff_not,
    Filter.EventuallyEq,
    ae_iff]
  have h4 : {ω : (n : ℕ) → E n |
      ¬ (⨅ T, ∏ n ∈ range T, (1 - harmChance κ H n (past n ω))) = (0 : ((n : ℕ) → E n) → ℝ≥0∞) ω}
      = {ω | ∑' n, harmChance κ H n (past n ω) ≠ ⊤ ∧ ∀ n, harmChance κ H n (past n ω) < 1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply]
    by_cases h5 : ∀ n, harmChance κ H n (past n ω) < 1
    · rw [prod_zero_iff _ h5]; exact ⟨fun h => ⟨h, h5⟩, fun h => h.1⟩
    · refine ⟨fun h => absurd ?_ h, fun h => absurd h.2 h5⟩
      obtain ⟨n, hn⟩ := not_forall.1 h5
      refine le_antisymm (iInf_le_of_le (n + 1) (le_of_eq ?_)) zero_le
      exact prod_eq_zero (mem_range.2 (Nat.lt_succ_self n)) (tsub_eq_zero_of_le (not_lt.1 hn))
  rw [h4]

end ExactLaw

section Rounds

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) A conditional chance as a quotient. -/
theorem cond_real [IsProbabilityMeasure μ] (J E : Set Ω) (hJ : MeasurableSet J) :
    (μ[|J]).real E = (μ.real J)⁻¹ * μ.real (J ∩ E) := by
  rw [measureReal_def, ProbabilityTheory.cond_apply hJ, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

/-- (helper) That no harm has come is known at the time. -/
theorem none_known (F : Filtration ℕ mΩ) (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (t : ℕ) :
    MeasurableSet[F t] (noneBefore H t) := by
  have h2 : noneBefore H t = ⋂ s ∈ (Finset.range t : Set ℕ), (H s)ᶜ := by
    ext ω; simp [noneBefore]
  rw [h2]
  refine @MeasurableSet.biInter _ _ (F t) _ _ (Set.to_countable _) fun s hs => ?_
  exact MeasurableSet.compl (F.mono (Nat.succ_le_of_lt (mem_range.1 hs)) _ (hH s))

/-- **`p t` is the mean of the chances over the histories still free of harm (after Proposition 11.13),** on any
probability space: the chance of a harm in round `t` given none before is the mean of its chance given what is known,
over what is still free of harm. -/
theorem mean_over_free [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H : ℕ → Set Ω)
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (t : ℕ) :
    (μ[|noneBefore H t]).real (H t) = ∫ ω, (μ⟦H t|F t⟧) ω ∂μ[|noneBefore H t] := by
  have hHm : ∀ s, MeasurableSet (H s) := fun s => F.le _ _ (hH s)
  have h1 : MeasurableSet[F t] (noneBefore H t) := none_known F H hH t
  rw [cond_real _ _ (F.le t _ h1), ProbabilityTheory.cond, integral_smul_measure, setIntegral_condExp (F.le t)
    ((integrable_const (1 : ℝ)).indicator (hHm t)) h1, setIntegral_indicator (hHm t), setIntegral_const, smul_eq_mul,
    smul_eq_mul, mul_one, ENNReal.toReal_inv]
  rfl

/-- (helper) A bound on the chance ever, by the chances of no harm in `T` rounds. -/
theorem ever_le_iff [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (ε : ℝ) :
    μ.real (⋃ t, H t) ≤ ε ↔ ∀ T, 1 - ε ≤ μ.real (noneBefore H T) := by
  have h1 := JointDraws.ever_eq (μ := μ) H hH
  have h2 : Antitone fun T => μ.real (noneBefore H T) := fun S T hST =>
    measureReal_mono fun ω h t ht => h t (ht.trans_le hST)
  constructor
  · intro h T
    have := h2.le_of_tendsto h1 T
    linarith
  · intro h
    have := ge_of_tendsto' h1 h
    linarith

/-- **What keeps the chance ever within `ε < 1` (after Proposition 11.13).** With `p t` the chance of a harm in round
`t` given none before, it is needed and enough that `∑ −ln(1 − p t) ≤ −ln(1 − ε)`, every `p t` being below one. The
sum is of terms at least `0`, and is stated by its partial sums. -/
theorem tolerance_iff [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (hp1 : ∀ t, p t ≤ 1) (ε : ℝ) (hε : ε < 1) :
    μ.real (⋃ t, H t) ≤ ε ↔
      (∀ t, p t < 1) ∧ ∀ T, ∑ t ∈ range T, -Real.log (1 - p t) ≤ -Real.log (1 - ε) := by
  rw [ever_le_iff H hH]
  simp_rw [JointDraws.chain_rule H hH p hp]
  have hε1 : 0 < 1 - ε := by linarith
  have key : (∀ t, p t < 1) → ∀ T, (1 - ε ≤ ∏ t ∈ range T, (1 - p t) ↔
      ∑ t ∈ range T, -Real.log (1 - p t) ≤ -Real.log (1 - ε)) := by
    intro h T
    have h2 : ∀ t ∈ range T, 1 - p t ≠ 0 := fun t _ => by have := h t; linarith
    have h3 : 0 < ∏ t ∈ range T, (1 - p t) := prod_pos fun t _ => by have := h t; linarith
    rw [sum_neg_distrib, neg_le_neg_iff, ← Real.log_prod h2, Real.log_le_log_iff hε1 h3]
  constructor
  · intro h
    have h1 : ∀ t, p t < 1 := by
      intro t
      refine lt_of_le_of_ne (hp1 t) fun h2 => ?_
      have h3 := h (t + 1)
      rw [prod_range_succ, h2, sub_self, mul_zero] at h3
      linarith
    exact ⟨h1, fun T => (key h1 T).1 (h T)⟩
  · exact fun h T => (key h.1 T).2 (h.2 T)

/-- **Enough: `∑ p t ≤ ε` (after Proposition 11.13).** -/
theorem tolerance_enough [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1) (ε : ℝ) (h : ∀ T, ∑ t ∈ range T, p t ≤ ε) :
    μ.real (⋃ t, H t) ≤ ε := by
  rw [ever_le_iff H hH]
  intro T
  rw [JointDraws.chain_rule H hH p hp]
  have h1 : ∀ T, 1 - ∑ t ∈ range T, p t ≤ ∏ t ∈ range T, (1 - p t) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, prod_range_succ]
      have h2 : ∏ t ∈ range T, (1 - p t) ≤ 1 :=
        prod_le_one₀ (fun t _ => by have := hp1 t; linarith) fun t _ => by have := hp0 t; linarith
      nlinarith [hp0 T]
  have := h1 T; have := h T; linarith

/-- **Needed: `∑ p t ≤ −ln(1 − ε)` (after Proposition 11.13).** -/
theorem tolerance_needs [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (hp1 : ∀ t, p t ≤ 1) (ε : ℝ) (hε : ε < 1) (h : μ.real (⋃ t, H t) ≤ ε) (T : ℕ) :
    ∑ t ∈ range T, p t ≤ -Real.log (1 - ε) := by
  obtain ⟨h1, h2⟩ := (tolerance_iff H hH p hp hp1 ε hε).1 h
  refine (sum_le_sum fun t _ => ?_).trans (h2 T)
  have h3 : 0 < 1 - p t := by have := h1 t; linarith
  have := Real.log_le_sub_one_of_pos h3
  linarith

/-- (helper) One term: it is `−ln(1 − p)` less about half of `p ^ 2`, which telescopes too. -/
theorem selection_term (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 1 / 100 * x / (1 + x) ∧
      -Real.log (1 - 1 / 100 * x / (1 + x)) = Real.log (1 + x) - Real.log (1 + 99 / 100 * x) ∧
      -Real.log (1 - 1 / 100 * x / (1 + x)) - (-Real.log (1 - 1 / 100 * x / (1 + x)) -
        (1 / (1 + 99 / 100 * x) - 1 / (1 + x))) / 194 ≤ 1 / 100 * x / (1 + x) ∧
      1 / 100 * x / (1 + x) ≤ -Real.log (1 - 1 / 100 * x / (1 + x)) - (-Real.log (1 - 1 / 100 * x / (1 + x)) -
        (1 / (1 + 99 / 100 * x) - 1 / (1 + x))) / 206 := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + 99 / 100 * x := by linarith
  set p := 1 / 100 * x / (1 + x) with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 / 200 := by rw [hp, div_le_iff₀ h1]; linarith
  have h3 : 1 - p = (1 + 99 / 100 * x) / (1 + x) := by rw [hp]; field_simp; ring
  have h4 : -Real.log (1 - p) = Real.log (1 + x) - Real.log (1 + 99 / 100 * x) := by
    rw [h3, Real.log_div h2.ne' h1.ne']; ring
  set v := 99 / 100 * x / (1 + 99 / 100 * x) with hv
  have hD : 1 / (1 + 99 / 100 * x) - 1 / (1 + x) = p * (1 - v) := by rw [hp, hv]; field_simp; ring
  have hv1 : 99 * p ≤ v := by
    rw [hp, hv, le_div_iff₀ h2, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ h1]; nlinarith
  have hv2 : v ≤ 100 * p := by
    have h5 : 100 * p = x / (1 + x) := by rw [hp]; ring
    rw [h5, hv, div_le_div_iff₀ h2 h1]; nlinarith
  have h5 := Real.abs_log_sub_add_sum_range_le (x := p) (by rw [abs_of_nonneg hp0]; linarith) 2
  rw [abs_of_nonneg hp0] at h5
  have h6 : p ^ (2 + 1) / (1 - p) ≤ 51 / 10000 * p ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg p) (sub_nonneg.2 hp1)]
  have h7 := abs_le.1 (h5.trans h6)
  simp only [sum_range_succ, range_zero, sum_empty, Nat.cast_zero, Nat.cast_one, zero_add, pow_one, div_one] at h7
  rw [hD]
  set L := -Real.log (1 - p) with hL
  have h8 : Real.log (1 - p) = -L := by rw [hL, neg_neg]
  rw [h8] at h7
  have h9 := mul_le_mul_of_nonneg_left hv1 hp0
  have h10 := mul_le_mul_of_nonneg_left hv2 hp0
  have h11 : p ^ (1 + 1) = p * p := by ring
  rw [h11] at h7
  have h13 := mul_nonneg hp0 hp0
  refine ⟨hp0, h4, ?_, ?_⟩ <;> nlinarith [h7.1, h7.2]

/-- (helper) A telescoping sum along `(99/100) ^ t`. -/
theorem falls_away (g : ℝ → ℝ) (hg : ContinuousAt g 0)
    (hmono : ∀ t : ℕ, g ((99 / 100) ^ (t + 1)) ≤ g ((99 / 100) ^ t)) :
    HasSum (fun t : ℕ => g ((99 / 100) ^ t) - g ((99 / 100) ^ (t + 1))) (g 1 - g 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun t => sub_nonneg.2 (hmono t)]
  have h1 : ∀ n, ∑ t ∈ range n, (g ((99 / 100) ^ t) - g ((99 / 100) ^ (t + 1))) =
      g 1 - g ((99 / 100) ^ n) := fun n => by
    rw [sum_range_sub' (fun t => g ((99 / 100) ^ t)) n, pow_zero]
  simp_rw [h1]
  exact (hg.tendsto.comp (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))).const_sub _

/-- **The chances can fall by selection alone (after Proposition 11.13).** Half of all worlds, `W`, harm in each round
with chance `1/100` given none before, and the others never. Then `p t = (1/100) r ^ t / (1 + r ^ t)` with
`r = 99/100`; the `−ln(1 − p t)` sum to `ln 2`; the `p t` sum to `0.692`, up to rounding; and a harm comes with chance
`1/2`, though in no world has the chance of a round fallen. -/
theorem selection_example [IsProbabilityMeasure μ] (W : Set Ω) (hW : MeasurableSet W) (hW2 : μ.real W = 1 / 2)
    (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (hsafe : ∀ t, H t ⊆ W)
    (hrate : ∀ t, (μ[|W ∩ noneBefore H t]).real (H t) = 1 / 100) (p : ℕ → ℝ) (hp : HarmChance μ H p) :
    (∀ t, p t = 1 / 100 * (99 / 100) ^ t / (1 + (99 / 100) ^ t)) ∧
      HasSum (fun t => -Real.log (1 - p t)) (Real.log 2) ∧ (∃ s, HasSum p s ∧ 0.6921 < s ∧ s < 0.6923) ∧
      μ.real (⋃ t, H t) = 1 / 2 := by
  have hN := JointDraws.noneBefore_meas H hH
  have h1 : ∀ t, μ.real (W ∩ noneBefore H t) = 1 / 2 * (99 / 100) ^ t := by
    intro t
    induction t with
    | zero =>
      have h2 : noneBefore H 0 = Set.univ := Set.eq_univ_of_forall fun ω t ht => absurd ht (Nat.not_lt_zero t)
      rw [h2, Set.inter_univ, hW2]; norm_num
    | succ t ih =>
      have h3 := hrate t
      have h4 : 0 < μ.real (W ∩ noneBefore H t) := by rw [ih]; positivity
      rw [cond_real _ _ (hW.inter (hN t)), inv_mul_eq_iff_eq_mul₀ h4.ne', ih] at h3
      have h5 := measureReal_inter_add_sdiff (μ := μ) (s := W ∩ noneBefore H t) (hH t)
      have h6 : W ∩ noneBefore H (t + 1) = (W ∩ noneBefore H t) \ H t := by
        rw [JointDraws.noneBefore_succ]; ext ω; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]; tauto
      rw [h6, pow_succ]; linarith
  have h2 : ∀ t, μ.real (noneBefore H t) = 1 / 2 * (1 + (99 / 100) ^ t) := by
    intro t
    have h3 := measureReal_inter_add_sdiff (μ := μ) (s := noneBefore H t) hW
    have h4 : noneBefore H t \ W = Wᶜ :=
      Set.Subset.antisymm (fun ω h => h.2) fun ω h => ⟨fun s _ h5 => h (hsafe s h5), h⟩
    rw [h4, probReal_compl_eq_one_sub hW, hW2, Set.inter_comm, h1] at h3
    linarith
  have h3 : ∀ t, p t = 1 / 100 * (99 / 100) ^ t / (1 + (99 / 100) ^ t) := by
    intro t
    have h4 := JointDraws.harmChance_step (μ := μ) H hH p hp t
    have h5 : H t ∩ noneBefore H t = W ∩ noneBefore H t ∩ H t := by
      ext ω; have := @hsafe t ω; simp only [Set.mem_inter_iff]; tauto
    have h6 := hrate t
    have h7 : 0 < μ.real (W ∩ noneBefore H t) := by rw [h1]; positivity
    rw [cond_real _ _ (hW.inter (hN t)), inv_mul_eq_iff_eq_mul₀ h7.ne', h1] at h6
    rw [h5, h6, h2] at h4
    rw [eq_div_iff (by positivity)]; linarith
  have hr : ∀ t : ℕ, (0 : ℝ) ≤ (99 / 100) ^ t ∧ ((99 : ℝ) / 100) ^ t ≤ 1 := fun t =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  have hL : HasSum (fun t => -Real.log (1 - p t)) (Real.log 2) := by
    have h4 := falls_away (fun x => Real.log (1 + x)) ?_ fun t => ?_
    · simp only [add_zero, Real.log_one, sub_zero, one_add_one_eq_two] at h4
      refine h4.congr_fun fun t => ?_
      rw [h3, (selection_term _ (hr t).1 (hr t).2).2.1, pow_succ, mul_comm (99 / 100 : ℝ)]
    · exact (Real.continuousAt_log (by norm_num)).comp (continuousAt_const.add continuousAt_id)
    · refine Real.log_le_log (by positivity) ?_
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 99 / 100) (by norm_num) (Nat.le_add_right t 1)
      linarith
  have hD : HasSum (fun t : ℕ => 1 / (1 + 99 / 100 * (99 / 100 : ℝ) ^ t) - 1 / (1 + (99 / 100) ^ t)) (1 / 2) := by
    have h4 := falls_away (fun x => -(1 / (1 + x))) ?_ fun t => ?_
    · have h5 : -(1 / ((1 : ℝ) + 1)) - -(1 / (1 + 0)) = 1 / 2 := by norm_num
      rw [h5] at h4
      refine h4.congr_fun fun t => ?_
      rw [pow_succ, mul_comm (99 / 100 : ℝ)]; ring
    · exact (continuousAt_const.div (continuousAt_const.add continuousAt_id)
        (show (1 : ℝ) + 0 ≠ 0 by norm_num)).neg
    · have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 99 / 100) (by norm_num) (Nat.le_add_right t 1)
      exact neg_le_neg (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hS : Summable p := Summable.of_nonneg_of_le (fun t => by rw [h3]; exact (selection_term _ (hr t).1 (hr t).2).1)
    (fun t => by
      have h4 : p t < 1 := by
        rw [h3, div_lt_one (by positivity)]; have := (hr t).1; linarith
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - p t)
      linarith) hL.summable
  refine ⟨h3, hL, ⟨_, hS.hasSum, ?_, ?_⟩, ?_⟩
  · have h4 := hasSum_le (fun t => ?_) (hL.sub ((hL.sub hD).div_const 194)) hS.hasSum
    · have := Real.log_two_gt_d9; have := Real.log_two_lt_d9; norm_num at *; linarith
    · have := (selection_term _ (hr t).1 (hr t).2).2.2.1
      rw [← h3] at this; exact this
  · have h4 := hasSum_le (fun t => ?_) hS.hasSum (hL.sub ((hL.sub hD).div_const 206))
    · have := Real.log_two_gt_d9; have := Real.log_two_lt_d9; norm_num at *; linarith
    · have := (selection_term _ (hr t).1 (hr t).2).2.2.2
      rw [← h3] at this; exact this
  · have h4 := JointDraws.ever_eq (μ := μ) H hH
    have h5 : Tendsto (fun T => μ.real (noneBefore H T)) atTop (𝓝 (1 / 2 * (1 + 0))) := by
      simp_rw [h2]
      exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_add 1).const_mul _
    have := tendsto_nhds_unique h4 h5
    linarith

/-! ### 4. The outside (after Proposition 11.13) -/

/-- **The outside bounds every regime (after Proposition 11.13).** `O t` is a harm by outside routes in round `t` and
`I t` one by the inside. If, given every history free of harm, the outside harms in round `t` with chance at least
`l t`, no harm comes in `T` rounds, by any route, with chance at most `∏ (1 − l t)`. Nothing is asked of the inside.
-/
theorem outside_bound [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (O I : ℕ → Set Ω)
    (hO : ∀ t, MeasurableSet[F (t + 1)] (O t)) (hI : ∀ t, MeasurableSet[F (t + 1)] (I t)) (l : ℕ → ℝ)
    (hl : ∀ t, l t ≤ 1)
    (h : ∀ t, ∀ᵐ ω ∂μ, ω ∈ noneBefore (fun s => O s ∪ I s) t → l t ≤ (μ⟦O t|F t⟧) ω) (T : ℕ) :
    μ.real (noneBefore (fun s => O s ∪ I s) T) ≤ ∏ t ∈ range T, (1 - l t) := by
  have hOm : ∀ s, MeasurableSet (O s) := fun s => F.le _ _ (hO s)
  have hIm : ∀ s, MeasurableSet (I s) := fun s => F.le _ _ (hI s)
  refine (JointDraws.chain_rule_bounds (μ := μ) (fun s => O s ∪ I s) (fun t => (hOm t).union (hIm t)) l hl T).2
    fun t _ h0 => ?_
  set J := noneBefore (fun s => O s ∪ I s) t with hJ
  have h1 : MeasurableSet[F t] J := none_known F _ (fun s => (hO s).union (hI s)) t
  have h3 := JointDraws.step_ge (F.le t) (O t) J (hOm t) h1 (l t) (hl t) (h t)
  have h4 : 0 < μ.real J := (measureReal_nonneg).lt_of_ne' (by rwa [measureReal_ne_zero_iff])
  rw [cond_real _ _ (F.le t _ h1)]
  rw [← div_eq_inv_mul, le_div_iff₀ h4]
  refine h3.trans (measureReal_mono ?_)
  exact fun ω hω => ⟨hω.2, Or.inl hω.1⟩

/-- (definition) Within `T` rounds the inside harms first: in a round before which no harm came, and in which the
outside brings none. -/
def insideFirst (O I : ℕ → Set Ω) (T : ℕ) : Set Ω :=
  {ω | ∃ t < T, ω ∈ noneBefore (fun s => O s ∪ I s) t ∧ ω ∈ I t ∧ ω ∉ O t}

/-- **What closing the inside can add, on the same draws (after Proposition 11.13).** If the outside's harms are those
it brings with the inside open, no harm comes in `T` rounds with the inside closed with chance at most that of no harm
with it open, plus the chance that the inside harms first. -/
theorem closing_same_draws [IsProbabilityMeasure μ] (O I : ℕ → Set Ω) (T : ℕ) :
    μ.real (noneBefore O T) ≤ μ.real (noneBefore (fun s => O s ∪ I s) T) + μ.real (insideFirst O I T) := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_cases h : ω ∈ noneBefore (fun s => O s ∪ I s) T
  · exact Or.inl h
  · right
    have h1 : ∃ t, t < T ∧ ω ∈ O t ∪ I t := by
      by_contra h2
      exact h fun t ht h3 => h2 ⟨t, ht, h3⟩
    classical
    obtain ⟨h2, h3⟩ := Nat.find_spec h1
    refine ⟨Nat.find h1, h2, fun s hs h4 => Nat.find_min h1 hs ⟨hs.trans h2, h4⟩, ?_, hω _ h2⟩
    exact h3.resolve_left (hω _ h2)

/-- **What closing the inside can add, with the same chances (after Proposition 11.13).** `μ` is the world with the
inside open and `ν` that with it closed; they may be different spaces. If in each round, given no harm before, the
outside harms with the same chance in both, the bound of `closing_same_draws` holds. -/
theorem closing_same_chances [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    [IsProbabilityMeasure ν] (O I : ℕ → Set Ω) (O' : ℕ → Set Ω') (hO : ∀ t, MeasurableSet (O t))
    (hI : ∀ t, MeasurableSet (I t)) (hO' : ∀ t, MeasurableSet (O' t))
    (hsame : ∀ t, μ (noneBefore (fun s => O s ∪ I s) t) ≠ 0 → ν (noneBefore O' t) ≠ 0 →
      (μ[|noneBefore (fun s => O s ∪ I s) t]).real (O t) = (ν[|noneBefore O' t]).real (O' t)) (T : ℕ) :
    ν.real (noneBefore O' T) ≤ μ.real (noneBefore (fun s => O s ∪ I s) T) + μ.real (insideFirst O I T) := by
  have hUm : ∀ t, MeasurableSet (O t ∪ I t) := fun t => (hO t).union (hI t)
  have hN : ∀ t, MeasurableSet (noneBefore (fun s => O s ∪ I s) t) := JointDraws.noneBefore_meas _ hUm
  have hN' : ∀ t, MeasurableSet (noneBefore O' t) := JointDraws.noneBefore_meas _ hO'
  induction T with
  | zero =>
    have h1 : noneBefore (fun s => O s ∪ I s) 0 = Set.univ :=
      Set.eq_univ_of_forall fun ω t ht => absurd ht (Nat.not_lt_zero t)
    rw [h1, probReal_univ]
    exact measureReal_le_one.trans (le_add_of_nonneg_right measureReal_nonneg)
  | succ T ih =>
    set J := noneBefore (fun s => O s ∪ I s) T with hJ
    set J' := noneBefore O' T with hJ'
    -- the inside first, in round `T` or before
    have h1 : μ.real (insideFirst O I T) + μ.real (J ∩ (I T \ O T)) ≤ μ.real (insideFirst O I (T + 1)) := by
      rw [← measureReal_union _ ((hN T).inter ((hI T).diff (hO T)))]
      · refine measureReal_mono ?_
        rintro ω (⟨t, ht, h⟩ | ⟨h2, h3, h4⟩)
        · exact ⟨t, ht.trans (Nat.lt_succ_self T), h⟩
        · exact ⟨T, Nat.lt_succ_self T, h2, h3, h4⟩
      · refine Set.disjoint_left.2 ?_
        rintro ω ⟨t, ht, _, h3, _⟩ ⟨h2, _⟩
        exact h2 t ht (Or.inr h3)
    have h2 : μ.real J = μ.real (noneBefore (fun s => O s ∪ I s) (T + 1)) +
        μ.real (J ∩ (I T \ O T)) + μ.real (J ∩ O T) := by
      rw [JointDraws.noneBefore_succ, ← measureReal_inter_add_sdiff (s := J) (hO T),
        ← measureReal_inter_add_sdiff (s := J \ O T) (hI T)]
      have e1 : J \ O T ∩ I T = J ∩ (I T \ O T) := by ext ω; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
      have e2 : (J \ O T) \ I T = (O T ∪ I T)ᶜ ∩ J := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union]; tauto
      rw [e1, e2]; ring
    have h3 : ν.real J' = ν.real (noneBefore O' (T + 1)) + ν.real (J' ∩ O' T) := by
      rw [JointDraws.noneBefore_succ, ← measureReal_inter_add_sdiff (s := J') (hO' T)]
      have e2 : J' \ O' T = (O' T)ᶜ ∩ J' := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]; tauto
      rw [e2]; ring
    by_cases h4 : μ J = 0
    · have h5 : μ.real J = 0 := by rw [measureReal_def, h4]; rfl
      have h6 : 0 ≤ ν.real (J' ∩ O' T) := measureReal_nonneg
      have h7 : 0 ≤ μ.real (J ∩ (I T \ O T)) := measureReal_nonneg
      have h8 : 0 ≤ μ.real (noneBefore (fun s => O s ∪ I s) (T + 1)) := measureReal_nonneg
      linarith
    by_cases h5 : ν J' = 0
    · have h6 : ν.real J' = 0 := by rw [measureReal_def, h5]; rfl
      have h7 : 0 ≤ ν.real (J' ∩ O' T) := measureReal_nonneg
      have h8 : 0 ≤ μ.real (insideFirst O I (T + 1)) := measureReal_nonneg
      have h9 : 0 ≤ μ.real (noneBefore (fun s => O s ∪ I s) (T + 1)) := measureReal_nonneg
      linarith
    have h6 := hsame T h4 h5
    rw [cond_real _ _ (hN T), cond_real _ _ (hN' T), ← hJ'] at h6
    have h7 : 0 < μ.real J := measureReal_nonneg.lt_of_ne' (by rwa [measureReal_ne_zero_iff])
    have h8 : 0 < ν.real J' := measureReal_nonneg.lt_of_ne' (by rwa [measureReal_ne_zero_iff])
    set o := (μ.real J)⁻¹ * μ.real (J ∩ O T) with ho
    have h9 : μ.real (J ∩ O T) = o * μ.real J := by rw [ho]; field_simp
    have h10 : ν.real (J' ∩ O' T) = o * ν.real J' := by rw [h6]; field_simp
    have h11 : 0 ≤ o := mul_nonneg (inv_nonneg.2 h7.le) measureReal_nonneg
    have h12 : o ≤ 1 := by
      rw [ho, ← div_eq_inv_mul, div_le_one h7]; exact measureReal_mono Set.inter_subset_left
    have h13 : 0 ≤ μ.real (insideFirst O I T) := measureReal_nonneg
    have h14 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 h12)
    have h15 := mul_nonneg h11 h13
    nlinarith

/-- **When the outside leaves a positive chance of no harm (after Proposition 11.13, with the model of Proposition
11.12).** The uncovered compute `c t` at the efficiency `E t` reaches the capability `K t` when `c t E t ≥ K t`; then
the round harms, given none before, with chance `q t < 1`, and otherwise with chance `0`. No harm ever has a positive
chance exactly when the `q t` of the rounds that reach it have a finite sum. -/
theorem outside_reach [IsProbabilityMeasure μ] (O : ℕ → Set Ω) (hO : ∀ t, MeasurableSet (O t)) (c E K q : ℕ → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t < 1) (hp : HarmChance μ O fun t => if K t ≤ c t * E t then q t else 0) :
    0 < μ.real (⋃ t, O t)ᶜ ↔ Summable fun t => if K t ≤ c t * E t then q t else 0 := by
  have h0 : ∀ t, 0 ≤ (if K t ≤ c t * E t then q t else 0) := fun t => by split_ifs; exacts [hq0 t, le_rfl]
  have h1 : ∀ t, (if K t ≤ c t * E t then q t else 0) < 1 := fun t => by split_ifs; exacts [hq1 t, one_pos]
  obtain ⟨h2, h3⟩ := JointDraws.no_harm_infinite_sum (μ := μ) O hO _ hp h0 fun t => (h1 t).le
  have h4 : μ.real (⋃ t, O t)ᶜ = 1 - μ.real (⋃ t, O t) := probReal_compl_eq_one_sub (MeasurableSet.iUnion hO)
  constructor
  · intro h
    by_contra h5
    have h6 := (h2 h5).2
    rw [h4, measureReal_def, h6] at h
    simp at h
  · intro h
    obtain ⟨c', hc, h5⟩ := h3 h h1
    have h6 := ge_of_tendsto' (JointDraws.ever_eq (μ := μ) O hO) h5
    rw [h4]; linarith

end Rounds

/-! ### 5. What size can bound -/

section Size

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) A sum of countably many measurable amounts is measurable. -/
theorem tsum_meas {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (f : ι → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    Measurable fun ω => ∑' i, f i ω := by
  simp_rw [tsum_eq_iSup_sum]
  exact Measurable.iSup fun S => Finset.measurable_sum S fun i _ => hf i

/-- (helper) Markov's inequality: a harm that needs the amount `V` to be at least `x` has chance at most `E[V] / x`.
-/
theorem amount_reaches (V : Ω → ℝ≥0∞) (hV : AEMeasurable V μ) (x : ℝ≥0) (hx : 0 < x) (harm : Set Ω)
    (hharm : ∀ᵐ ω ∂μ, ω ∈ harm → x ≤ V ω) : μ harm ≤ (∫⁻ ω, V ω ∂μ) / x := by
  refine (measure_mono_ae (show harm ≤ᵐ[μ] {ω | (x : ℝ≥0∞) ≤ V ω} from hharm)).trans ?_
  exact meas_ge_le_lintegral_div hV (by exact_mod_cast hx.ne') ENNReal.coe_ne_top

/-- **What size can bound, (a).** `z` units escape together, nothing else does, and `P z` is then the law of what
happens, with `W` all that they bring about. If that is at most `ν z` on average, the harm, that `W` reaches `x`, has
chance at most `ν z / x`; so `γ* ≤ ν / x` in Proposition 11.3, at every scale `Zb`. -/
theorem size_potency (P : ℝ → Measure Ω) (W : Ω → ℝ≥0∞) (hW : Measurable W) (ν x : ℝ≥0) (hx : 0 < x) (Zb : ℝ)
    (hmean : ∀ z, 0 < z → z ≤ Zb → ∫⁻ ω, W ω ∂(P z) ≤ ν * ENNReal.ofReal z) :
    (∀ z, 0 < z → z ≤ Zb → (P z).real {ω | x ≤ W ω} ≤ ν / x * z) ∧
      Review5.gammaStar (fun z => (P z).real {ω | x ≤ W ω}) Zb ≤ ν / x := by
  have h1 : ∀ z, 0 < z → z ≤ Zb → (P z).real {ω | x ≤ W ω} ≤ ν / x * z := by
    intro z hz hzb
    have h2 := (amount_reaches (μ := P z) W hW.aemeasurable x hx {ω | x ≤ W ω}
      (Eventually.of_forall fun ω h => h)).trans
      (ENNReal.div_le_div_right (hmean z hz hzb) x)
    have h3 : (ν : ℝ≥0∞) * ENNReal.ofReal z / x = ENNReal.ofReal (ν / x * z) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by exact_mod_cast hx),
        ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_coe_nnreal, div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [h3] at h2
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  refine ⟨h1, Real.sSup_le ?_ (by positivity)⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (div_le_iff₀ hz.1).2 (h1 z hz.1 hz.2)

/-- **What size can bound, (b).** `hold t` is that every certificate has held up to round `t`, `y t` the exposure that
escapes in it, `E t` the charged exposure, and `ι t` the escape bound: while the certificates hold, `y t` has a mean
of at most `ι t E t` given what has been observed. `W` is all that the units that escaped while they held bring about,
`E[W] ≤ ν E[∑ y t]`, and `W₀` all that comes by other routes. If the charges `(ν / x) ι t E t` sum to at most `L` on
every such path, a harm while the certificates hold, which needs `W₀ + W ≥ x`, has chance at most `E[W₀] / x + L`. -/
theorem size_ledger [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (hold : ℕ → Set Ω)
    (hhold : ∀ t, MeasurableSet[F t] (hold t)) (y E ι : ℕ → Ω → ℝ≥0∞) (hy : ∀ t, Measurable (y t))
    (hesc : ∀ t, ∀ᵐ ω ∂μ, ω ∈ hold t → (μ⁻[y t|F t]) ω ≤ ι t ω * E t ω) (W₀ W : Ω → ℝ≥0∞) (hW₀ : Measurable W₀)
    (hW : Measurable W) (ν x : ℝ≥0) (hx : 0 < x)
    (hmean : ∫⁻ ω, W ω ∂μ ≤ ν * ∫⁻ ω, ∑' t, (hold t).indicator (y t) ω ∂μ) (L : ℝ≥0∞)
    (hcharge : ∀ᵐ ω ∂μ, ∑' t, (hold t).indicator (fun ω => ν / x * (ι t ω * E t ω)) ω ≤ L) (harm : Set Ω)
    (hharm : ∀ᵐ ω ∂μ, ω ∈ harm → x ≤ W₀ ω + W ω) : μ harm ≤ (∫⁻ ω, W₀ ω ∂μ) / x + L := by
  have hx0 : (x : ℝ≥0∞) ≠ 0 := by exact_mod_cast hx.ne'
  have hm : ∀ t, MeasurableSet (hold t) := fun t => F.le t _ (hhold t)
  refine (amount_reaches (fun ω => W₀ ω + W ω) (hW₀.add hW).aemeasurable x hx harm hharm).trans ?_
  rw [lintegral_add_left hW₀, ENNReal.add_div]
  refine add_le_add le_rfl ?_
  -- what escapes while the certificates hold
  have h1 : ∀ t, ∫⁻ ω, (hold t).indicator (y t) ω ∂μ ≤ ∫⁻ ω, (hold t).indicator (μ⁻[y t|F t]) ω ∂μ := fun t => by
    rw [lintegral_indicator (hm t), lintegral_indicator (hm t), setLIntegral_condLExp (F.le t) μ _ (hhold t)]
  have h2 : (∫⁻ ω, W ω ∂μ) / x ≤ ∫⁻ ω, ∑' t, (hold t).indicator (fun ω => ν / x * (μ⁻[y t|F t]) ω) ω ∂μ := by
    have h3 : ∀ t, Measurable ((hold t).indicator (μ⁻[y t|F t])) := fun t =>
      ((measurable_condLExp (F t) μ (y t)).mono (F.le t) le_rfl).indicator (hm t)
    calc (∫⁻ ω, W ω ∂μ) / x ≤ ν * (∫⁻ ω, ∑' t, (hold t).indicator (y t) ω ∂μ) / x := ENNReal.div_le_div_right hmean _
      _ = ν / x * ∑' t, ∫⁻ ω, (hold t).indicator (y t) ω ∂μ := by
          rw [lintegral_tsum fun t => ((hy t).indicator (hm t)).aemeasurable, div_eq_mul_inv, div_eq_mul_inv]; ring
      _ ≤ ν / x * ∑' t, ∫⁻ ω, (hold t).indicator (μ⁻[y t|F t]) ω ∂μ := mul_le_mul' le_rfl (tsum_le_tsum h1)
      _ = ∫⁻ ω, ν / x * ∑' t, (hold t).indicator (μ⁻[y t|F t]) ω ∂μ := by
          rw [← lintegral_tsum fun t => (h3 t).aemeasurable, lintegral_const_mul _ (tsum_meas _ h3)]
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun t => ?_
          by_cases h : ω ∈ hold t
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, mul_zero]
  refine h2.trans ?_
  calc _ ≤ ∫⁻ _ω, L ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_all_iff.2 hesc, hcharge] with ω h3 h4
        refine (tsum_le_tsum fun t => ?_).trans h4
        by_cases h : ω ∈ hold t
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]; exact mul_le_mul' le_rfl (h3 t h)
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    _ = L := by simp

/-- **What size can bound, (c): attained.** One unit that brings about `x` with chance `ν / x ≤ 1`, and nothing
otherwise, brings about `ν` on average and reaches `x` with chance exactly `ν / x`. -/
theorem size_attained (ν x : ℝ≥0) (hx : 0 < x) (hν : ν ≤ x) :
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧ ∫⁻ w, (w : ℝ≥0∞) ∂ρ = ν ∧ ρ {w | x ≤ w} = ν / x := by
  obtain ⟨h1, h2, h3⟩ := StockRest.rare_facts (ν / x) x (div_le_one_of_le₀ hν zero_le) 1 one_pos
  have h4 : ∫⁻ w, (w : ℝ≥0∞) ∂StockRest.rare (ν / x) x = ν := by
    simp only [ENNReal.rpow_one] at h2
    rw [h2, ← ENNReal.coe_mul, div_mul_cancel₀ _ hx.ne']
  refine ⟨_, h1, h4, le_antisymm ?_ ?_⟩
  · have h5 := amount_reaches (μ := StockRest.rare (ν / x) x) (fun w => (w : ℝ≥0∞))
      measurable_coe_nnreal_ennreal.aemeasurable x hx {w | x ≤ w} (Eventually.of_forall fun w h => by exact_mod_cast h)
    rwa [h4] at h5
  · rw [← ENNReal.coe_div hx.ne']
    exact h3.trans (measure_mono fun w hw => by rw [Set.mem_singleton_iff] at hw; exact hw.symm.le)

/-- **What size can bound, (d).** `s j i` is the size of the `i`-th piece of step `j` (`0` if there is none), and
`o j i` what it sets off, on average at most `R` times its size given all that is known at the step. A release of at
most `b` on average then adds at most `R ^ j b` in step `j`, and at most `b / (1 − R)` in all, if `R < 1`. -/
theorem set_off_total [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (s o : ℕ → ℕ → Ω → ℝ≥0∞)
    (hs : ∀ j i, Measurable (s j i)) (ho : ∀ j i, Measurable (o j i)) (R b : ℝ≥0) (hR : R < 1)
    (hset : ∀ j i, ∀ᵐ ω ∂μ, (μ⁻[o j i|F j]) ω ≤ R * s j i ω)
    (hnext : ∀ j, ∀ᵐ ω ∂μ, ∑' i, s (j + 1) i ω ≤ ∑' i, o j i ω) (h0 : ∫⁻ ω, ∑' i, s 0 i ω ∂μ ≤ b) :
    (∀ j, ∫⁻ ω, ∑' i, s j i ω ∂μ ≤ R ^ j * b) ∧ ∫⁻ ω, ∑' j, ∑' i, s j i ω ∂μ ≤ (b / (1 - R) : ℝ≥0) := by
  have h1 : ∀ j, ∫⁻ ω, ∑' i, s j i ω ∂μ ≤ R ^ j * b := by
    intro j
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      calc ∫⁻ ω, ∑' i, s (j + 1) i ω ∂μ ≤ ∫⁻ ω, ∑' i, o j i ω ∂μ := lintegral_mono_ae (hnext j)
        _ = ∑' i, ∫⁻ ω, o j i ω ∂μ := lintegral_tsum fun i => (ho j i).aemeasurable
        _ ≤ ∑' i, ∫⁻ ω, R * s j i ω ∂μ := tsum_le_tsum fun i => by
            rw [← lintegral_condLExp (F.le j) μ]; exact lintegral_mono_ae (hset j i)
        _ = R * ∫⁻ ω, ∑' i, s j i ω ∂μ := by
            rw [lintegral_tsum fun i => (hs j i).aemeasurable, ← ENNReal.tsum_mul_left]
            exact tsum_congr fun i => lintegral_const_mul _ (hs j i)
        _ ≤ R * (R ^ j * b) := mul_le_mul' le_rfl ih
        _ = R ^ (j + 1) * b := by ring
  refine ⟨h1, ?_⟩
  rw [lintegral_tsum fun j => (tsum_meas _ fun i => hs j i).aemeasurable]
  refine (tsum_le_tsum h1).trans (le_of_eq ?_)
  have h2 : (1 : ℝ≥0) - R ≠ 0 := (tsub_pos_of_lt hR).ne'
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.coe_div h2, ENNReal.coe_sub, ENNReal.coe_one,
    div_eq_mul_inv, mul_comm]

end Size

section Branching

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (definition) How many pieces there are in generation `n`: one at first, and then all that the pieces of the
generation before set off. -/
def gen (ξ : ℕ → ℕ → Ω → ℕ) : ℕ → Ω → ℕ
  | 0 => fun _ => 1
  | n + 1 => fun ω => ∑ i ∈ range (gen ξ n ω), ξ n i ω

/-- (definition) The function `g` that generates the law `P`: `g(s) = ∑ P(k) s ^ k`. -/
noncomputable def pgf (P : Measure ℕ) (s : ℝ≥0∞) : ℝ≥0∞ := ∫⁻ k, s ^ k ∂P

/-- (definition) Each piece, on its own, sets off a number of pieces with the one law `P`: `ξ n i` is what the `i`-th
piece of generation `n` sets off. -/
structure Branching (μ : Measure Ω) (P : Measure ℕ) (ξ : ℕ → ℕ → Ω → ℕ) : Prop where
  meas : ∀ n i, Measurable (ξ n i)
  law : ∀ n i, μ.map (ξ n i) = P
  indep : iIndepFun (fun (q : ℕ × ℕ) (ω : Ω) => ξ q.1 q.2 ω) μ

/-- (helper) There is such a process for every law `P`. -/
theorem branching_exists (P : Measure ℕ) [IsProbabilityMeasure P] :
    ∃ (μ : Measure (ℕ × ℕ → ℕ)) (_ : IsProbabilityMeasure μ), Branching μ P fun n i ω => ω (n, i) := by
  refine ⟨Measure.infinitePi fun _ => P, inferInstance, fun n i => measurable_pi_apply _, fun n i => ?_, ?_⟩
  · exact Measure.infinitePi_map_eval (μ := fun _ : ℕ × ℕ => P) (n, i)
  · exact iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => P) (X := fun _ y => y) fun _ => measurable_id

/-- (helper) A sum of a random number of terms is measurable. -/
theorem sum_upto_meas {Ω : Type*} [MeasurableSpace Ω] (N : Ω → ℕ) (hN : Measurable N) (f : ℕ → Ω → ℕ)
    (hf : ∀ i, Measurable (f i)) : Measurable fun ω => ∑ i ∈ range (N ω), f i ω := by
  have h1 : Measurable fun a : ℕ × Ω => ∑ i ∈ range a.1, f i a.2 :=
    measurable_from_prod_countable_right fun n =>
      (Finset.measurable_sum (range n) fun i _ => hf i : Measurable fun y => ∑ i ∈ range n, f i y)
  exact h1.comp (hN.prodMk measurable_id)

/-- (definition) What the pieces listed in `S` set off. -/
@[instance_reducible] def before (ξ : ℕ → ℕ → Ω → ℕ) (S : Set (ℕ × ℕ)) : MeasurableSpace Ω :=
  ⨆ q ∈ S, MeasurableSpace.comap (fun ω => ξ q.1 q.2 ω) inferInstance

omit mΩ in
/-- (helper) Generation `n` is decided by what the generations before it set off. -/
theorem gen_known (ξ : ℕ → ℕ → Ω → ℕ) (n : ℕ) : Measurable[before ξ {q | q.1 < n}] (gen ξ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    refine @sum_upto_meas Ω (before ξ {q | q.1 < n + 1}) (gen ξ n) ?_ (ξ n) fun i => ?_
    · exact ih.mono (biSup_mono fun q hq => Nat.lt_succ_of_lt hq) le_rfl
    · exact (comap_measurable (fun ω => ξ n i ω)).mono (le_iSup₂_of_le (n, i) (Nat.lt_succ_self n) le_rfl) le_rfl

omit mΩ in
/-- (helper) What a generation sets off is known from it. -/
theorem power_known (ξ : ℕ → ℕ → Ω → ℕ) (n i : ℕ) (s : ℝ≥0∞) :
    Measurable[before ξ {q | q.1 = n}] fun ω => s ^ ξ n i ω := by
  have h1 : MeasurableSpace.comap (fun ω => ξ n i ω) inferInstance ≤ before ξ {q | q.1 = n} :=
    le_iSup₂_of_le (f := fun (q : ℕ × ℕ) (_ : q ∈ {q : ℕ × ℕ | q.1 = n}) =>
      MeasurableSpace.comap (fun ω => ξ q.1 q.2 ω) inferInstance) (n, i) rfl le_rfl
  have h2 : Measurable fun m : ℕ => s ^ m := measurable_from_nat
  exact h2.comp ((comap_measurable (fun ω => ξ n i ω)).mono h1 le_rfl)

/-- (helper) `k` pieces of one generation, by independence. -/
theorem power_mean {P : Measure ℕ} {ξ : ℕ → ℕ → Ω → ℕ} (h : Branching μ P ξ) (n k : ℕ) (s : ℝ≥0∞) :
    ∫⁻ ω, ∏ i ∈ range k, s ^ ξ n i ω ∂μ = pgf P s ^ k := by
  have h0 : Measurable fun m : ℕ => s ^ m := measurable_from_nat
  have h1 : iIndepFun (fun (i : ℕ) (ω : Ω) => ξ n i ω) μ :=
    h.indep.precomp (g := fun i : ℕ => (n, i)) fun i j hij => (Prod.mk.inj hij).2
  have h2 := lintegral_prod_eq_prod_lintegral_of_indepFun (range k) (fun i ω => s ^ ξ n i ω)
    (h1.comp (fun _ m => s ^ m) fun _ => h0) fun i => h0.comp (h.meas n i)
  have h3 : ∀ i, ∫⁻ ω, s ^ ξ n i ω ∂μ = pgf P s := fun i => by
    rw [pgf, ← h.law n i, lintegral_map h0 (h.meas n i)]
  rw [h2, prod_congr rfl fun i _ => h3 i, prod_const, card_range]

/-- (helper) A mean, by the values of a count. -/
theorem by_value (N : Ω → ℕ) (hN : Measurable N) (f : ℕ → Ω → ℝ≥0∞) (hf : ∀ k, Measurable (f k)) :
    ∫⁻ ω, f (N ω) ω ∂μ = ∑' k, ∫⁻ ω, (N ⁻¹' {k}).indicator (fun _ => 1) ω * f k ω ∂μ := by
  have h1 : ∀ k, Measurable fun ω => (N ⁻¹' {k}).indicator (fun _ => (1 : ℝ≥0∞)) ω * f k ω := fun k =>
    (measurable_const.indicator (hN (measurableSet_singleton k))).mul (hf k)
  rw [← lintegral_tsum fun k => (h1 k).aemeasurable]
  refine lintegral_congr fun ω => ?_
  rw [tsum_eq_single (N ω)]
  · rw [Set.indicator_of_mem (show ω ∈ N ⁻¹' {N ω} from rfl), one_mul]
  · intro k hk
    rw [Set.indicator_of_notMem (fun h1 : ω ∈ N ⁻¹' {k} => hk h1.symm), zero_mul]

/-- (helper) What some pieces set off are events. -/
theorem before_le {P : Measure ℕ} {ξ : ℕ → ℕ → Ω → ℕ} (h : Branching μ P ξ) (S : Set (ℕ × ℕ)) : before ξ S ≤ mΩ := by
  exact iSup₂_le fun q _ => (h.meas q.1 q.2).comap_le

/-- (helper) A generation is independent of those before it. -/
theorem rounds_apart {P : Measure ℕ} {ξ : ℕ → ℕ → Ω → ℕ} (h : Branching μ P ξ) (n : ℕ) :
    Indep (before ξ {q | q.1 < n}) (before ξ {q | q.1 = n}) μ := by
  have h1 : Disjoint {q : ℕ × ℕ | q.1 < n} {q : ℕ × ℕ | q.1 = n} := by
    rw [Set.disjoint_left]
    intro q h1 h2
    exact absurd h2 (ne_of_lt h1)
  exact indep_iSup_of_disjoint (m := fun q : ℕ × ℕ => MeasurableSpace.comap (fun ω => ξ q.1 q.2 ω) inferInstance)
    (fun q => (h.meas q.1 q.2).comap_le) h.indep.iIndep h1

/-- (helper) The next generation, given that this one has `k` pieces. -/
theorem one_value {P : Measure ℕ} {ξ : ℕ → ℕ → Ω → ℕ} (h : Branching μ P ξ) (n k : ℕ) (s : ℝ≥0∞) :
    ∫⁻ ω, (gen ξ n ⁻¹' {k}).indicator (fun _ => 1) ω * ∏ i ∈ range k, s ^ ξ n i ω ∂μ =
      (∫⁻ ω, (gen ξ n ⁻¹' {k}).indicator (fun _ => 1) ω ∂μ) * pgf P s ^ k := by
  have h1 : Measurable[before ξ {q | q.1 = n}] fun ω => ∏ i ∈ range k, s ^ ξ n i ω :=
    @Finset.measurable_prod _ _ _ _ _ _ (before ξ {q | q.1 = n}) _ (range k) fun i _ => power_known ξ n i s
  have h2 : MeasurableSet[before ξ {q | q.1 < n}] (gen ξ n ⁻¹' {k}) := gen_known ξ n (measurableSet_singleton k)
  have h3 : Measurable[before ξ {q | q.1 < n}] ((gen ξ n ⁻¹' {k}).indicator fun _ => (1 : ℝ≥0∞)) :=
    measurable_const.indicator h2
  rw [← power_mean h n k s]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (before_le h _) (before_le h _)
    (rounds_apart h n) h3 h1

/-- (helper) One generation more is one more use of `g`. -/
theorem next_gen {P : Measure ℕ} {ξ : ℕ → ℕ → Ω → ℕ} (h : Branching μ P ξ) (n : ℕ) (s : ℝ≥0∞) :
    ∫⁻ ω, s ^ gen ξ (n + 1) ω ∂μ = ∫⁻ ω, pgf P s ^ gen ξ n ω ∂μ := by
  have hgm : Measurable (gen ξ n) := (gen_known ξ n).mono (before_le h _) le_rfl
  have h1 : ∀ k, Measurable fun ω => ∏ i ∈ range k, s ^ ξ n i ω := fun k =>
    Finset.measurable_prod _ fun i _ => (power_known ξ n i s).mono (before_le h _) le_rfl
  have h2 := by_value (μ := μ) (gen ξ n) hgm (fun k ω => ∏ i ∈ range k, s ^ ξ n i ω) h1
  have h3 := by_value (μ := μ) (gen ξ n) hgm (fun k _ => pgf P s ^ k) fun k => measurable_const
  have h4 : ∀ ω, s ^ gen ξ (n + 1) ω = ∏ i ∈ range (gen ξ n ω), s ^ ξ n i ω := fun ω =>
    (prod_pow_eq_pow_sum _ _ _).symm
  rw [lintegral_congr h4, h2, h3]
  refine tsum_congr fun k => ?_
  rw [one_value h, lintegral_mul_const _ (measurable_const.indicator (hgm (measurableSet_singleton k)))]

/-- (helper) Generation `n` is generated by `g` used `n` times. -/
theorem gen_pgf [IsProbabilityMeasure μ] {P : Measure ℕ} {ξ : ℕ → ℕ → Ω → ℕ} (h : Branching μ P ξ) (n : ℕ) :
    ∀ s : ℝ≥0∞, ∫⁻ ω, s ^ gen ξ n ω ∂μ = (pgf P)^[n] s := by
  induction n with
  | zero => intro s; simp [gen]
  | succ n ih => intro s; rw [next_gen h, ih, Function.iterate_succ_apply]

/-- (helper) `g` rises. -/
theorem pgf_mono (P : Measure ℕ) : Monotone (pgf P) := by
  exact fun s t hst => lintegral_mono fun k => pow_le_pow_left' hst k

/-- (helper) `g` used again and again from `0` rises to the least root of `g(s) = s` in `[0, 1]`. -/
theorem least_root (P : Measure ℕ) [IsProbabilityMeasure P] :
    IsLeast {s | s ≤ 1 ∧ pgf P s = s} (⨆ n, (pgf P)^[n] 0) := by
  have hone : pgf P 1 = 1 := by simp [pgf]
  have hup : Monotone fun n => (pgf P)^[n] 0 := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply]
    exact (pgf_mono P).iterate n zero_le
  have hbound : ∀ s, pgf P s ≤ s → ∀ n, (pgf P)^[n] 0 ≤ s := by
    intro s hs n
    induction n with
    | zero => exact zero_le
    | succ n ih => rw [Function.iterate_succ_apply']; exact (pgf_mono P ih).trans hs
  refine ⟨⟨iSup_le (hbound 1 hone.le), ?_⟩, fun s hs => iSup_le (hbound s hs.2.le)⟩
  have h1 : pgf P (⨆ n, (pgf P)^[n] 0) = ⨆ n, pgf P ((pgf P)^[n] 0) := by
    have h2 : ∀ k : ℕ, (⨆ n, (pgf P)^[n] 0) ^ k = ⨆ n, ((pgf P)^[n] 0) ^ k := fun k =>
      tendsto_nhds_unique ((ENNReal.continuous_pow k).continuousAt.tendsto.comp (tendsto_atTop_iSup hup))
        (tendsto_atTop_iSup fun i j hij => pow_le_pow_left' (hup hij) k)
    rw [pgf]
    simp_rw [h2]
    exact lintegral_iSup (fun n => measurable_from_nat) fun i j hij k => pow_le_pow_left' (hup hij) k
  rw [h1]
  refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun n => ?_)
  · rw [← Function.iterate_succ_apply' (pgf P) n 0]; exact le_iSup (fun n => (pgf P)^[n] 0) (n + 1)
  · refine le_trans (hup (Nat.le_succ n)) ?_
    simp only [Function.iterate_succ_apply']
    exact le_iSup (fun n => pgf P ((pgf P)^[n] 0)) n

/-- (helper) The line never dies out with chance one less that root. -/
theorem lives_on [IsProbabilityMeasure μ] {P : Measure ℕ} [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → ℕ}
    (h : Branching μ P ξ) :
    μ {ω | ∀ n, 0 < gen ξ n ω} = 1 - ⨆ n, (pgf P)^[n] 0 := by
  have hgm : ∀ n, Measurable (gen ξ n) := fun n =>
    (gen_known ξ n).mono (iSup₂_le fun q _ => (h.meas q.1 q.2).comap_le) le_rfl
  have h0 : ∀ n, MeasurableSet {ω | gen ξ n ω = 0} := fun n => hgm n (measurableSet_singleton 0)
  have h1 : ∀ n, μ {ω | gen ξ n ω = 0} = (pgf P)^[n] 0 := by
    intro n
    rw [← gen_pgf h n 0, ← lintegral_indicator_one (h0 n)]
    refine lintegral_congr fun ω => ?_
    by_cases h2 : gen ξ n ω = 0
    · rw [Set.indicator_of_mem (show ω ∈ {ω | gen ξ n ω = 0} from h2), h2, pow_zero]; rfl
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | gen ξ n ω = 0} from h2), zero_pow h2]
  have h2 : Monotone fun n => {ω | gen ξ n ω = 0} := by
    refine monotone_nat_of_le_succ fun n ω (hω : gen ξ n ω = 0) => ?_
    change ∑ i ∈ range (gen ξ n ω), ξ n i ω = 0
    rw [hω, range_zero, sum_empty]
  have h3 : {ω | ∀ n, 0 < gen ξ n ω} = (⋃ n, {ω | gen ξ n ω = 0})ᶜ := by
    ext ω; simp [Nat.pos_iff_ne_zero]
  rw [h3, prob_compl_eq_one_sub (MeasurableSet.iUnion h0), h2.measure_iUnion]
  simp_rw [h1]

/-- (helper) At a mean above one, `g(s) ≤ s` at some `s < 1`. -/
theorem root_below_one (P : Measure ℕ) [IsProbabilityMeasure P] (hR : 1 < ∫⁻ k, (k : ℝ≥0∞) ∂P) :
    ∃ s : ℝ≥0∞, s < 1 ∧ pgf P s ≤ s := by
  -- finitely many numbers carry a mean above one
  rw [lintegral_countable', ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hR
  obtain ⟨K, hK⟩ := hR
  set m := ∑ k ∈ range K, (k : ℝ≥0∞) * P {k} with hm
  have hm1 : m ≠ ⊤ := ENNReal.sum_ne_top.2 fun k _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top k) (measure_ne_top _ _)
  -- a number below one whose `K`-th power is still large enough
  have h1 : ∃ s : ℝ≥0, 0 < s ∧ s < 1 ∧ 1 ≤ (s : ℝ≥0∞) ^ K * m := by
    lift m to ℝ≥0 using hm1 with m'
    have h2 : Tendsto (fun s : ℝ≥0 => s ^ K * m') (𝓝[<] 1) (𝓝 (1 ^ K * m')) :=
      ((continuous_pow K).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hne : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
    have h3 : (1 : ℝ≥0) < 1 ^ K * m' := by rw [one_pow, one_mul]; exact_mod_cast hK
    obtain ⟨s, h4, h5, h6⟩ := ((h2.eventually (lt_mem_nhds h3)).and
      ((eventually_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)))).exists
    exact ⟨s, h6, h5, by exact_mod_cast h4.le⟩
  obtain ⟨s, hs0, hs1, h2⟩ := h1
  refine ⟨s, by exact_mod_cast hs1, ?_⟩
  -- `1 − s ^ k ≥ (1 − s) k s ^ K` for `k < K`
  have h3 : ∀ k < K, s ^ k + (1 - s) * (s ^ K * k) ≤ 1 := by
    intro k hk
    rw [← NNReal.coe_le_coe]
    push_cast [NNReal.coe_sub hs1.le]
    have h4 : (0 : ℝ) < s := by exact_mod_cast hs0
    have h5 : (s : ℝ) < 1 := by exact_mod_cast hs1
    have h6 := mul_neg_geom_sum (s : ℝ) k
    have h7 : (k : ℝ) * (s : ℝ) ^ K ≤ ∑ i ∈ range k, (s : ℝ) ^ i := by
      calc (k : ℝ) * (s : ℝ) ^ K = ∑ _i ∈ range k, (s : ℝ) ^ K := by simp
        _ ≤ _ := sum_le_sum fun i hi => pow_le_pow_of_le_one h4.le h5.le ((mem_range.1 hi).le.trans hk.le)
    have h8 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ 1 - s)
    nlinarith
  have h4 : pgf P s + (1 - s : ℝ≥0) * (s ^ K * m) ≤ 1 := by
    have h5 : ∫⁻ k, ((s : ℝ≥0∞) ^ k + if k < K then ((1 - s : ℝ≥0) : ℝ≥0∞) * (s ^ K * k) else 0) ∂P ≤ ∫⁻ _k, 1 ∂P := by
      refine lintegral_mono fun k => ?_
      split_ifs with hk
      · have h6 := ENNReal.coe_le_coe.2 (h3 k hk)
        push_cast at h6 ⊢; exact h6
      · rw [add_zero]; exact pow_le_one' (ENNReal.coe_le_one_iff.2 hs1.le) k
    rw [lintegral_add_left measurable_from_nat] at h5
    have h6 : ∫⁻ k, (if k < K then ((1 - s : ℝ≥0) : ℝ≥0∞) * (s ^ K * k) else 0) ∂P = (1 - s : ℝ≥0) * (s ^ K * m) := by
      rw [lintegral_countable', tsum_eq_sum (s := range K) fun k hk => by
        rw [ite_eq_right (fun h => hk (mem_range.2 h)), zero_mul], hm, mul_sum, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [ite_eq_left (mem_range.1 hk)]; ring
    rw [h6] at h5
    simpa [pgf] using h5
  have h5 : pgf P s + (1 - s : ℝ≥0) ≤ s + (1 - s : ℝ≥0) := by
    have h6 : (s : ℝ≥0∞) + (1 - s : ℝ≥0) = 1 := by exact_mod_cast add_tsub_cancel_of_le hs1.le
    rw [h6]
    refine le_trans (add_le_add le_rfl ?_) h4
    calc ((1 - s : ℝ≥0) : ℝ≥0∞) = (1 - s : ℝ≥0) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul' le_rfl h2
  exact (ENNReal.add_le_add_iff_right ENNReal.coe_ne_top).1 h5

/-- **What size can bound, (e).** Each piece, on its own, sets off a number of like pieces with one law `P`, of mean
above one (it may be infinite). Let `q` be the least root in `[0, 1]` of `q = g(q)`. Then `1 − q > 0`; the line never
dies out with chance `1 − q`; and from one piece of any size `z > 0` the total passes every threshold `x` with chance
at least `1 − q`. -/
theorem grows_past [IsProbabilityMeasure μ] {P : Measure ℕ} [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → ℕ}
    (h : Branching μ P ξ) (hR : 1 < ∫⁻ k, (k : ℝ≥0∞) ∂P) :
    ∃ q, IsLeast {s | s ≤ 1 ∧ pgf P s = s} q ∧ 0 < 1 - q ∧ μ {ω | ∀ n, 0 < gen ξ n ω} = 1 - q ∧
      ∀ (z : ℝ) (x : ℝ), 0 < z → 1 - q ≤ μ {ω | ∃ n, x < z * ∑ j ∈ range n, (gen ξ j ω : ℝ)} := by
  refine ⟨_, least_root P, ?_, lives_on h, fun z x hz => ?_⟩
  · obtain ⟨s, hs1, hs2⟩ := root_below_one P hR
    refine tsub_pos_of_lt (lt_of_le_of_lt (iSup_le fun n => ?_) hs1)
    induction n with
    | zero => exact zero_le
    | succ n ih => rw [Function.iterate_succ_apply']; exact (pgf_mono P ih).trans hs2
  · rw [← lives_on h]
    refine measure_mono fun ω (hω : ∀ n, 0 < gen ξ n ω) => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (x / z)
    refine ⟨n, ?_⟩
    have h1 : (n : ℝ) ≤ ∑ j ∈ range n, (gen ξ j ω : ℝ) := by
      calc (n : ℝ) = ∑ _j ∈ range n, (1 : ℝ) := by simp
        _ ≤ _ := sum_le_sum fun j _ => by exact_mod_cast hω j
    rw [div_lt_iff₀ hz] at hn
    calc x < n * z := hn
      _ = z * n := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hz.le

/-- **What size can bound, (e): the geometric law.** With `P(k) = (1 − a) a ^ k` and `a = R / (1 + R)` the mean is
`R`, and for `R > 1` the least root is `1 / R`. -/
theorem geometric_root (P : Measure ℕ) (R : ℝ≥0) (hR : 1 < R)
    (hP : ∀ k, P {k} = ((1 / (1 + R) * (R / (1 + R)) ^ k : ℝ≥0) : ℝ≥0∞)) :
    ∫⁻ k, (k : ℝ≥0∞) ∂P = R ∧ IsLeast {s | s ≤ 1 ∧ pgf P s = s} ((1 / R : ℝ≥0) : ℝ≥0∞) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast one_pos.trans hR
  have hR1 : (1 : ℝ) < R := by exact_mod_cast hR
  have hg : ∀ s : ℝ≥0, s ≤ 1 → pgf P s = ((1 / (1 + R - R * s) : ℝ≥0) : ℝ≥0∞) := by
    intro s hs
    have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
    have h1 : ((R : ℝ) / (1 + R) * s) < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; nlinarith
    have h2 : HasSum (fun k : ℕ => ((s ^ k * (1 / (1 + R) * (R / (1 + R)) ^ k) : ℝ≥0) : ℝ))
        ((1 / (1 + R - R * s) : ℝ≥0) : ℝ) := by
      have h3 := (hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (R : ℝ) / (1 + R) * s) h1).mul_left
         (1 / (1 + (R : ℝ)))
      have h4 : R * s ≤ 1 + R := by rw [← NNReal.coe_le_coe]; push_cast; nlinarith
      have h5 : (0 : ℝ) < 1 + (R : ℝ) - R * s := by nlinarith
      have h6 : (1 / (1 + (R : ℝ))) * (1 - (R : ℝ) / (1 + R) * s)⁻¹ = ((1 / (1 + R - R * s) : ℝ≥0) : ℝ) := by
        have h7 : (1 : ℝ) - (R : ℝ) / (1 + R) * s = (1 + (R : ℝ) - R * s) / (1 + R) := by field_simp
        push_cast [NNReal.coe_sub h4]
        rw [h7, inv_div]; field_simp
      rw [← h6]
      refine h3.congr_fun fun k => ?_
      push_cast; rw [mul_pow]; ring
    rw [pgf, lintegral_countable']
    simp_rw [hP]
    have h3 := ENNReal.tsum_coe_eq (NNReal.hasSum_coe.1 h2)
    rw [← h3]
    exact tsum_congr fun k => by push_cast; rfl
  constructor
  · have h1 : ((R : ℝ) / (1 + R)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (R : ℝ) / (1 + R))
      (by rwa [Real.norm_of_nonneg (by positivity)])).mul_left (1 / (1 + (R : ℝ)))
    have h3 : (1 / (1 + (R : ℝ))) * ((R : ℝ) / (1 + R) / (1 - (R : ℝ) / (1 + R)) ^ 2) = R := by field_simp; ring
    rw [h3] at h2
    have h4 : HasSum (fun k : ℕ => (((k : ℝ≥0) * (1 / (1 + R) * (R / (1 + R)) ^ k) : ℝ≥0) : ℝ)) (R : ℝ) := by
      refine h2.congr_fun fun k => ?_
      push_cast; ring
    rw [lintegral_countable']
    simp_rw [hP]
    have h5 := ENNReal.tsum_coe_eq (NNReal.hasSum_coe.1 h4)
    rw [← h5]
    exact tsum_congr fun k => by push_cast; rfl
  · have h1 : (1 / R : ℝ≥0) ≤ 1 := (div_le_one (one_pos.trans hR)).2 hR.le
    refine ⟨⟨by exact_mod_cast h1, ?_⟩, fun s hs => ?_⟩
    · rw [hg _ h1]
      congr 1
      rw [← NNReal.coe_inj]
      have h2 : R * (1 / R) ≤ 1 + R := by rw [mul_one_div_cancel (one_pos.trans hR).ne']; exact le_self_add
      push_cast [NNReal.coe_sub h2]
      have h3 : (R : ℝ) * (1 / R) = 1 := mul_one_div_cancel hR0.ne'
      rw [h3]; ring
    · obtain ⟨h2, h3⟩ := hs
      lift s to ℝ≥0 using (h2.trans_lt ENNReal.one_lt_top).ne
      have h2' : s ≤ 1 := by exact_mod_cast h2
      rw [hg s h2'] at h3
      have h4 : (1 / (1 + R - R * s) : ℝ≥0) = s := by exact_mod_cast h3
      have h5 : (s : ℝ) ≤ 1 := by exact_mod_cast h2'
      have h6 : R * s ≤ 1 + R := by rw [← NNReal.coe_le_coe]; push_cast; nlinarith
      have h7 := congrArg (fun r : ℝ≥0 => (r : ℝ)) h4
      push_cast [NNReal.coe_sub h6] at h7
      have h8 : (0 : ℝ) < 1 + (R : ℝ) - R * s := by nlinarith
      rw [div_eq_iff h8.ne'] at h7
      have h9 : (1 - (s : ℝ)) * ((R : ℝ) * s - 1) = 0 := by nlinarith
      have h10 : 1 / (R : ℝ) ≤ s := by
        rw [div_le_iff₀ hR0]
        rcases mul_eq_zero.1 h9 with h11 | h11
        · have : (s : ℝ) = 1 := by linarith
          rw [this]; linarith
        · linarith
      have h11 : (1 / R : ℝ≥0) ≤ s := by rw [← NNReal.coe_le_coe]; push_cast; exact h10
      exact_mod_cast h11

/-- **One piece passes every threshold (after "What size can bound", (e)).** With the geometric law of mean `R > 1`,
one piece of any size `z > 0` passes every `x` with chance at least `1 − 1 / R`. -/
theorem geometric_survives [IsProbabilityMeasure μ] {P : Measure ℕ} [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → ℕ}
    (h : Branching μ P ξ) (R : ℝ≥0) (hR : 1 < R)
    (hP : ∀ k, P {k} = ((1 / (1 + R) * (R / (1 + R)) ^ k : ℝ≥0) : ℝ≥0∞)) (z x : ℝ) (hz : 0 < z) :
    1 - ((1 / R : ℝ≥0) : ℝ≥0∞) ≤ μ {ω | ∃ n, x < z * ∑ j ∈ range n, (gen ξ j ω : ℝ)} := by
  obtain ⟨h1, h2⟩ := geometric_root P R hR hP
  obtain ⟨q, h3, _, _, h4⟩ := grows_past h (by rw [h1]; exact_mod_cast hR)
  rw [h2.unique h3]
  exact h4 z x hz

/-- **Where the rate is known only on average.** With `R` equal to `0` or `3/2` with equal chance, the mean is below
one. With the geometric law (`geometric_survives`) one piece still passes every threshold with chance at least
`(1/2)(1 − 2/3) = 1/6`. (For another law of mean `3/2` the chance can be smaller: `WearOutControls.another_law_less`.)
-/
theorem worked_two_rates : (1 / 2 : ℝ) * 0 + 1 / 2 * (3 / 2) < 1 ∧ (1 / 2 : ℝ) * (1 - 1 / (3 / 2)) = 1 / 6 := by
  norm_num

end Branching

end Veil.WearOut
