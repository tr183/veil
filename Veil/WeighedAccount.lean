/-
veil: release 56, a world that may end otherwise: the weighed account and the weakened floor (Section 5). PROOFS,
23 December 2026.
The statements are those of statements/WeighedAccount_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.WeighedAccount: the ledger where another cause may end the world

The ledger of Corollary 5.2 counts every round as if it will be reached. Suppose instead that another cause may end the
world in any round. `E t` is the event that round `t` is reached, known to the bottleneck before round `t`; `F t` is
what it has observed by then; given that, round `t + 1` is reached with chance at most `1 − r` where round `t` is, and
not at all elsewhere. A harm of round `t` needs `E t`. Everything here is on any probability space with a filtration,
for allotments that adapt to the past in any way, and under any dependence between rounds.

1. The martingale argument: `account_supermartingale` (what remains of the allowance, weighed by the chance that the
   round is reached, plus what has been charged, is a supermartingale) and `charges_le` (the charges of the rounds that
   are reached come to at most `L₀` in the mean).
2. The weighed account: `weighed_account` by round `T`, `weighed_account_ever` for all time; the bound of Corollary
   5.2's second form needs only `∑ (1 − r) ^ t a t ≤ L₀` on every path. `weighed_account_schedule` allows a rate of the
   other end that changes from round to round. `ledger_ever` is the case `r = 0`: Corollary 5.2's second form for all
   time on any probability space, and `ledger_rounds` the same over any set of rounds. The allotments need not be known
   before the round for the bound, only for `charges_le`.
3. `weighed_account_fixed`: for allotments fixed in advance the chances are asked only given that the round is reached,
   not given every past.
4. `steady_charge`: a steady charge `a` costs `a / r` for all time.
5. The weakened floor: `floor_within`, `weakened_floor`. If a round that is reached harms with chance at least `q` and
   otherwise brings another end with chance at most `r`, the chance of a harm, ever, is at least `q / (q + r − q r)`.
   The two chances are asked only given that the round is reached. `weakened_floor_every_past` is the case where they
   hold given every past. `floor_certain`: at `r = 0` harm is certain.
6. Failing closed: `missed_failure`. If work stops for good at a failure that is noticed, and a share of at most `ζ`
   goes unnoticed, the chance that a failure is ever missed is at most `ζ`; over `k` starts, `k ζ`
   (`missed_failure_starts`).
7. The worked figures.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace Veil.WeighedAccount

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. The martingale argument -/

/-- (definition) What remains of the allowance `L₀` before round `t`, with the charge of round `s` weighed by `w s`. -/
noncomputable def left (w : ℕ → ℝ) (a : ℕ → Ω → ℝ) (L₀ : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  L₀ - ∑ s ∈ range t, w s * a s ω

/-- (definition) The account: what remains, over the weight of the round, where the round is reached; zero elsewhere. -/
noncomputable def account (w : ℕ → ℝ) (a : ℕ → Ω → ℝ) (L₀ : ℝ) (E : ℕ → Set Ω) (t : ℕ) (ω : Ω) : ℝ :=
  left w a L₀ t ω / w t * (E t).indicator (fun _ => 1) ω

/-- (definition) What the rounds reached before round `t` have been charged. -/
noncomputable def charged (a : ℕ → Ω → ℝ) (E : ℕ → Set Ω) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ range t, a s ω * (E s).indicator (fun _ => 1) ω

omit mΩ in
/-- (helper) One more round. -/
theorem left_succ (w : ℕ → ℝ) (a : ℕ → Ω → ℝ) (L₀ : ℝ) (t : ℕ) (ω : Ω) :
    left w a L₀ (t + 1) ω = left w a L₀ t ω - w t * a t ω := by
  rw [left, left, sum_range_succ]; ring

/-- (helper) What remains is between zero and `L₀`. -/
theorem left_bounds (w : ℕ → ℝ) (hw : ∀ t, 0 < w t) (a : ℕ → Ω → ℝ) (L₀ : ℝ) (ha0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, w t * a t ω ≤ L₀) (t : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ left w a L₀ t ω ∧ left w a L₀ t ω ≤ L₀ := by
  filter_upwards [hL t, ae_all_iff.2 ha0] with ω h1 h2
  exact ⟨sub_nonneg.2 h1, sub_le_self _ (sum_nonneg fun s _ => mul_nonneg (hw s).le (h2 s))⟩

/-- (helper) An allotment is at most the allowance over its weight, so it has a mean. -/
theorem charge_integrable [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (ham : ∀ t, StronglyMeasurable[F t] (a t)) (ha0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, w t * a t ω ≤ L₀) (t : ℕ) : Integrable (a t) μ := by
  refine Integrable.of_bound ((ham t).mono (F.le t)).aestronglyMeasurable (L₀ / w t) ?_
  filter_upwards [left_bounds w hw a L₀ ha0 hL (t + 1), left_bounds w hw a L₀ ha0 hL t, ha0 t] with ω h1 h2 h3
  rw [left_succ] at h1
  rw [Real.norm_of_nonneg h3, le_div_iff₀ (hw t), mul_comm]
  linarith [h1.1, h2.2]

/-- **The account is a supermartingale.** Let `w` be weights above zero. If, given the past, the next round is reached
with chance at most `w (t + 1) / w t` where this one is, and not at all elsewhere, and if the weighed allotments, each
known before its round, stay within `L₀` on every path, then what remains over the weight of the round, plus what the
rounds reached so far have been charged, never rises in the mean, given any past. -/
theorem account_supermartingale [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F t] (E t)) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, w t * (μ⟦E (t + 1)|F t⟧) ω ≤ w (t + 1) * (E t).indicator (fun _ => 1) ω)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (ham : ∀ t, StronglyMeasurable[F t] (a t)) (ha0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, w t * a t ω ≤ L₀) :
    Supermartingale (fun t => account w a L₀ E t + charged a E t) F μ := by
  have hone : ∀ t, StronglyMeasurable[F t] ((E t).indicator fun _ => (1 : ℝ)) := fun t =>
    stronglyMeasurable_const.indicator (hE t)
  have hleft : ∀ t, StronglyMeasurable[F t] (left w a L₀ (t + 1)) := fun t =>
    stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun s hs =>
      ((ham s).mono (F.mono (Nat.lt_succ_iff.1 (mem_range.1 hs)))).const_mul (w s))
  have hleft' : ∀ t, StronglyMeasurable[F t] (left w a L₀ t) := fun t =>
    stronglyMeasurable_const.sub (Finset.stronglyMeasurable_fun_sum _ fun s hs =>
      ((ham s).mono (F.mono (mem_range.1 hs).le)).const_mul (w s))
  have hacc : ∀ t, StronglyMeasurable[F t] (account w a L₀ E t) := fun t =>
    (by simpa only [div_eq_mul_inv] using (hleft' t).mul_const (w t)⁻¹ :
      StronglyMeasurable[F t] fun ω => left w a L₀ t ω / w t).mul (hone t)
  have hch : ∀ t, StronglyMeasurable[F t] (charged a E (t + 1)) := fun t =>
    Finset.stronglyMeasurable_fun_sum _ fun s hs =>
      ((ham s).mul (hone s)).mono (F.mono (Nat.lt_succ_iff.1 (mem_range.1 hs)))
  have hch' : ∀ t, StronglyMeasurable[F t] (charged a E t) := fun t =>
    Finset.stronglyMeasurable_fun_sum _ fun s hs => ((ham s).mul (hone s)).mono (F.mono (mem_range.1 hs).le)
  have hindb : ∀ t ω, ‖(E t).indicator (fun _ => (1 : ℝ)) ω‖ ≤ 1 := fun t ω => by
    by_cases h : ω ∈ E t <;> simp [h]
  have hchi : ∀ t, Integrable (charged a E t) μ := fun t => by
    refine integrable_finsetSum _ fun s _ => ?_
    exact (charge_integrable F w hw a L₀ ham ha0 hL s).mul_bdd (c := 1)
      ((hone s).mono (F.le s)).aestronglyMeasurable (Eventually.of_forall (hindb s))
  have hacci : ∀ t, Integrable (account w a L₀ E t) μ := fun t => by
    refine Integrable.of_bound ((hacc t).mono (F.le t)).aestronglyMeasurable (L₀ / w t) ?_
    filter_upwards [left_bounds w hw a L₀ ha0 hL t] with ω h1
    rw [account, norm_mul, Real.norm_of_nonneg (div_nonneg h1.1 (hw t).le)]
    calc left w a L₀ t ω / w t * ‖(E t).indicator (fun _ => (1 : ℝ)) ω‖ ≤ left w a L₀ t ω / w t * 1 :=
          mul_le_mul_of_nonneg_left (hindb t ω) (div_nonneg h1.1 (hw t).le)
      _ ≤ L₀ / w t := by rw [mul_one]; exact div_le_div_of_nonneg_right h1.2 (hw t).le
  refine supermartingale_nat (fun t => (hacc t).add (hch' t)) (fun t => (hacci t).add (hchi t)) fun t => ?_
  have h1 : μ[account w a L₀ E (t + 1)|F t] =ᵐ[μ]
      (fun ω => left w a L₀ (t + 1) ω / w (t + 1)) * μ⟦E (t + 1)|F t⟧ := by
    refine condExp_stronglyMeasurable_mul_of_bound (F.le t)
      (by simpa only [div_eq_mul_inv] using (hleft t).mul_const (w (t + 1))⁻¹)
      ((integrable_const (1 : ℝ)).indicator (F.le _ _ (hE (t + 1)))) (L₀ / w (t + 1)) ?_
    filter_upwards [left_bounds w hw a L₀ ha0 hL (t + 1)] with ω h2
    rw [Real.norm_of_nonneg (div_nonneg h2.1 (hw _).le)]
    exact div_le_div_of_nonneg_right h2.2 (hw _).le
  have h2 : μ[charged a E (t + 1)|F t] = charged a E (t + 1) :=
    condExp_of_stronglyMeasurable (F.le t) (hch t) (hchi (t + 1))
  filter_upwards [condExp_add (m := F t) (hacci (t + 1)) (hchi (t + 1)), h1, hreach t,
    left_bounds w hw a L₀ ha0 hL (t + 1)] with ω h3 h4 h5 h6
  rw [h3, Pi.add_apply, h4, h2, Pi.mul_apply, Pi.add_apply]
  have h7 : left w a L₀ (t + 1) ω / w (t + 1) * (μ⟦E (t + 1)|F t⟧) ω ≤
      left w a L₀ (t + 1) ω / w t * (E t).indicator (fun _ => 1) ω := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (hw _) (hw _), mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ h6.1
    linarith
  have h8 : left w a L₀ (t + 1) ω / w t = left w a L₀ t ω / w t - a t ω := by
    rw [left_succ, sub_div, mul_div_cancel_left₀ _ (hw t).ne']
  have h9 : charged a E (t + 1) ω = charged a E t ω + a t ω * (E t).indicator (fun _ => 1) ω := by
    exact sum_range_succ _ _
  rw [h8] at h7
  rw [h9, account]
  linarith

/-- **The charges of the rounds that are reached come to at most `L₀` in the mean.** With `w 0 = 1`. -/
theorem charges_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F t] (E t)) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t) (hw0 : w 0 = 1)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, w t * (μ⟦E (t + 1)|F t⟧) ω ≤ w (t + 1) * (E t).indicator (fun _ => 1) ω)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (ham : ∀ t, StronglyMeasurable[F t] (a t)) (ha0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, w t * a t ω ≤ L₀) (T : ℕ) :
    ∑ t ∈ range T, ∫ ω in E t, a t ω ∂μ ≤ L₀ := by
  have h0 : 0 ≤ L₀ := by
    obtain ⟨ω, h1⟩ := (hL 0).exists
    simpa using h1
  have hM := account_supermartingale F E hE w hw hreach a L₀ ham ha0 hL
  have h1 := hM.setIntegral_le (Nat.zero_le T) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h1
  have hint := fun s => charge_integrable F w hw a L₀ ham ha0 hL s
  have hEm : ∀ s, MeasurableSet (E s) := fun s => F.le _ _ (hE s)
  have hmul : ∀ s, (fun ω => a s ω * (E s).indicator (fun _ => (1 : ℝ)) ω) = (E s).indicator (a s) := fun s => by
    funext ω
    by_cases h : ω ∈ E s <;> simp [h]
  have hterm : ∀ s, Integrable (fun ω => a s ω * (E s).indicator (fun _ => (1 : ℝ)) ω) μ := fun s => by
    rw [hmul]; exact (hint s).indicator (hEm s)
  -- the start of the account is at most `L₀`
  have h2 : ∫ ω, (account w a L₀ E 0 + charged a E 0) ω ∂μ ≤ L₀ := by
    have h3 : ∀ ω, (account w a L₀ E 0 + charged a E 0) ω ≤ L₀ := fun ω => by
      by_cases h : ω ∈ E 0 <;> simp [account, charged, left, hw0, h, h0]
    calc ∫ ω, (account w a L₀ E 0 + charged a E 0) ω ∂μ ≤ ∫ _ω, L₀ ∂μ :=
          integral_mono (hM.integrable 0) (integrable_const _) h3
      _ = L₀ := by simp
  -- the account never falls below zero
  have h4 : ∑ t ∈ range T, ∫ ω in E t, a t ω ∂μ ≤ ∫ ω, (account w a L₀ E T + charged a E T) ω ∂μ := by
    have h5 : ∑ t ∈ range T, ∫ ω in E t, a t ω ∂μ = ∫ ω, charged a E T ω ∂μ := by
      unfold charged
      rw [integral_finsetSum _ fun s _ => hterm s]
      refine sum_congr rfl fun s _ => ?_
      rw [hmul, integral_indicator (hEm s)]
    rw [h5]
    refine integral_mono_ae (integrable_finsetSum _ fun s _ => hterm s) (hM.integrable T) ?_
    filter_upwards [left_bounds w hw a L₀ ha0 hL T] with ω h6
    rw [Pi.add_apply]
    have h7 : 0 ≤ account w a L₀ E T ω :=
      mul_nonneg (div_nonneg h6.1 (hw T).le) (Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
    linarith
  exact h4.trans (h1.trans h2)

/-! ### 2. The weighed account -/

/-- (helper) The chances of the harms that come while the certificates hold sum to at most `L₀`. The conditional chances
are themselves allotments known before their rounds, so the allotments given need not be. -/
theorem certified_harms_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E H G : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F t] (E t)) (hH : ∀ t, MeasurableSet (H t)) (hGm : ∀ t, MeasurableSet (G t))
    (hHE : ∀ t, H t ⊆ E t) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t) (hw0 : w 0 = 1)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, w t * (μ⟦E (t + 1)|F t⟧) ω ≤ w (t + 1) * (E t).indicator (fun _ => 1) ω)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, w t * a t ω ≤ L₀) (T : ℕ) :
    ∑ t ∈ range T, μ.real (H t ∩ G t) ≤ L₀ := by
  set p : ℕ → Ω → ℝ := fun t => μ⟦H t ∩ G t|F t⟧ with hp
  have hHG : ∀ t, MeasurableSet (H t ∩ G t) := fun t => (hH t).inter (hGm t)
  have hone : ∀ t, Integrable ((H t ∩ G t).indicator fun _ => (1 : ℝ)) μ := fun t =>
    (integrable_const _).indicator (hHG t)
  have hp0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ p t ω := fun t => by
    exact condExp_nonneg (Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have hpL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, w t * p t ω ≤ L₀ := fun T => by
    filter_upwards [hL T, ae_all_iff.2 hcover] with ω h1 h2
    exact (sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h2 t) (hw t).le).trans h1
  have h1 := charges_le F E hE w hw hw0 hreach p L₀ (fun t => stronglyMeasurable_condExp) hp0 hpL T
  have h2 : ∀ t, ∫ ω in E t, p t ω ∂μ = μ.real (H t ∩ G t) := fun t => by
    rw [hp, setIntegral_condExp (F.le t) (hone t) (hE t), integral_indicator (hHG t), setIntegral_const, smul_eq_mul,
      mul_one, measureReal_restrict_apply (hHG t),
      Set.inter_eq_self_of_subset_left (Set.inter_subset_left.trans (hHE t))]
  simpa only [h2] using h1

/-- (helper) From the certified harms to the harms, by round `T`; the certificates are nested. -/
theorem by_round (H G : ℕ → Set Ω) (hG : Antitone G) (L₀ : ℝ) (T : ℕ) [IsProbabilityMeasure μ]
    (h : ∑ t ∈ range T, μ.real (H t ∩ G t) ≤ L₀) : μ (⋃ t ∈ range T, H t) ≤ μ (G T)ᶜ + ENNReal.ofReal L₀ := by
  have hsub : ⋃ t ∈ range T, H t ⊆ (G T)ᶜ ∪ ⋃ t ∈ range T, H t ∩ G t := by
    intro ω hω
    simp only [Set.mem_iUnion, mem_range] at hω
    obtain ⟨t, ht, h3⟩ := hω
    by_cases h4 : ω ∈ G t
    · exact Or.inr (Set.mem_biUnion (mem_range.2 ht) ⟨h3, h4⟩)
    · exact Or.inl fun h5 => h4 (hG ht.le h5)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  rw [← ofReal_measureReal (μ := μ) (s := ⋃ t ∈ range T, H t ∩ G t) (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal ((measureReal_biUnion_finset_le _ _).trans h)

/-- (helper) From the certified harms to the harms, for all time. -/
theorem for_all_time [IsProbabilityMeasure μ] (H G : ℕ → Set Ω) (L₀ : ℝ)
    (h : ∀ T, ∑ t ∈ range T, μ.real (H t ∩ G t) ≤ L₀) : μ (⋃ t, H t) ≤ μ (⋂ t, G t)ᶜ + ENNReal.ofReal L₀ := by
  have hsub : ⋃ t, H t ⊆ (⋂ t, G t)ᶜ ∪ ⋃ t, H t ∩ G t := by
    intro ω hω
    obtain ⟨t, h3⟩ := Set.mem_iUnion.1 hω
    by_cases h4 : ω ∈ ⋂ t, G t
    · exact Or.inr (Set.mem_iUnion.2 ⟨t, h3, Set.mem_iInter.1 h4 t⟩)
    · exact Or.inl h4
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_iUnion_le _).trans ?_)))
  refine ENNReal.tsum_le_of_sum_range_le fun T => ?_
  have h1 : ∑ t ∈ range T, μ (H t ∩ G t) = ENNReal.ofReal (∑ t ∈ range T, μ.real (H t ∩ G t)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ => measureReal_nonneg]
    exact sum_congr rfl fun t _ => (ofReal_measureReal (measure_ne_top μ _)).symm
  rw [h1]
  exact ENNReal.ofReal_le_ofReal (h T)

/-- **The weighed account, for a rate that changes from round to round.** The weights are `w 0 = 1` and `w t > 0`; given
the past, round `t + 1` is reached with chance at most `w (t + 1) / w t` where round `t` is, and not at all elsewhere.
A harm of round `t` needs round `t` to be reached. While the certificates hold (`G t`, nested), the chance of a harm in
round `t`, given what the bottleneck has observed, is at most the allotment `a t`. If the weighed allotments stay within
`L₀` on every path, the chance of a harm by round `T` is at most the chance that the certificates fail by `T` plus `L₀`.
-/
theorem weighed_account_schedule [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E H G : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F t] (E t)) (hH : ∀ t, MeasurableSet (H t)) (hGm : ∀ t, MeasurableSet (G t))
    (hG : Antitone G) (hHE : ∀ t, H t ⊆ E t) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t) (hw0 : w 0 = 1)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, w t * (μ⟦E (t + 1)|F t⟧) ω ≤ w (t + 1) * (E t).indicator (fun _ => 1) ω)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, w t * a t ω ≤ L₀) (T : ℕ) :
    μ (⋃ t ∈ range T, H t) ≤ μ (G T)ᶜ + ENNReal.ofReal L₀ := by
  exact by_round H G hG L₀ T (certified_harms_le F E H G hE hH hGm hHE w hw hw0 hreach a L₀ hcover hL T)

/-- (helper) A fixed rate, in the form of the weights. -/
theorem fixed_rate (F : Filtration ℕ mΩ) (E : ℕ → Set Ω) (r : ℝ) (hr : r < 1)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, (μ⟦E (t + 1)|F t⟧) ω ≤ (1 - r) * (E t).indicator (fun _ => 1) ω) (t : ℕ) :
    ∀ᵐ ω ∂μ, (1 - r) ^ t * (μ⟦E (t + 1)|F t⟧) ω ≤ (1 - r) ^ (t + 1) * (E t).indicator (fun _ => 1) ω := by
  filter_upwards [hreach t] with ω h1
  rw [pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (pow_pos (by linarith) t).le

/-- **The weighed account.** In every round another cause ends the world with chance at least `r`, given the past: round
`t + 1` is reached with chance at most `1 − r` where round `t` is, and not at all elsewhere. The premises on the harms
and the certificates are those of Corollary 5.2's second form, and a harm of round `t` needs round `t` to be reached.
Then it is enough that `∑ (1 − r) ^ t a t ≤ L₀` on every path, in place of `∑ a t ≤ L₀`: the chance of a harm by round
`T` is at most the chance that the certificates fail by `T` plus `L₀`. -/
theorem weighed_account [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E H G : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F t] (E t)) (hH : ∀ t, MeasurableSet (H t)) (hGm : ∀ t, MeasurableSet (G t))
    (hG : Antitone G) (hHE : ∀ t, H t ⊆ E t) (r : ℝ) (hr : r < 1)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, (μ⟦E (t + 1)|F t⟧) ω ≤ (1 - r) * (E t).indicator (fun _ => 1) ω)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, (1 - r) ^ t * a t ω ≤ L₀) (T : ℕ) :
    μ (⋃ t ∈ range T, H t) ≤ μ (G T)ᶜ + ENNReal.ofReal L₀ := by
  exact weighed_account_schedule F E H G hE hH hGm hG hHE (fun t => (1 - r) ^ t) (fun t => pow_pos (by linarith) t)
    (pow_zero _) (fixed_rate F E r hr hreach) a L₀ hcover hL T

/-- **The weighed account, for all time.** Under the premises of `weighed_account`, the chance of a harm, ever, is at
most the chance that the certificates ever fail plus `L₀`. The certificates need not be nested. -/
theorem weighed_account_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E H G : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F t] (E t)) (hH : ∀ t, MeasurableSet (H t)) (hGm : ∀ t, MeasurableSet (G t))
    (hHE : ∀ t, H t ⊆ E t) (r : ℝ) (hr : r < 1)
    (hreach : ∀ t, ∀ᵐ ω ∂μ, (μ⟦E (t + 1)|F t⟧) ω ≤ (1 - r) * (E t).indicator (fun _ => 1) ω)
    (a : ℕ → Ω → ℝ) (L₀ : ℝ) (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, (1 - r) ^ t * a t ω ≤ L₀) :
    μ (⋃ t, H t) ≤ μ (⋂ t, G t)ᶜ + ENNReal.ofReal L₀ := by
  exact for_all_time H G L₀ (certified_harms_le F E H G hE hH hGm hHE (fun t => (1 - r) ^ t)
    (fun t => pow_pos (by linarith) t) (pow_zero _) (fixed_rate F E r hr hreach) a L₀ hcover hL)

/-- **The ledger is the case `r = 0`.** Corollary 5.2, second form, for all time, on any probability space with a
filtration: where nothing else ends the world, allotments within `L₀` on every path bound the chance of a harm, ever, by
the chance that the certificates ever fail plus `L₀`. -/
theorem ledger_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H G : ℕ → Set Ω)
    (hH : ∀ t, MeasurableSet (H t)) (hGm : ∀ t, MeasurableSet (G t)) (a : ℕ → Ω → ℝ) (L₀ : ℝ)
    (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ a t ω) (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, a t ω ≤ L₀) :
    μ (⋃ t, H t) ≤ μ (⋂ t, G t)ᶜ + ENNReal.ofReal L₀ := by
  refine weighed_account_ever F (fun _ => Set.univ) H G (fun _ => MeasurableSet.univ) hH hGm
    (fun _ => Set.subset_univ _) 0 one_pos (fun t => Eventually.of_forall fun ω => ?_) a L₀ hcover (by simpa using hL)
  simp only [Set.indicator_univ, sub_zero, one_mul]
  rw [condExp_const (F.le t)]

/-- **The ledger over a set of rounds.** The same for the harms of the rounds in `J` alone, finitely many or infinitely
many: only the charges and the certificates of those rounds enter. -/
theorem ledger_rounds [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (J : Set ℕ) [DecidablePred (· ∈ J)]
    (H G : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (hGm : ∀ t, MeasurableSet (G t)) (a : ℕ → Ω → ℝ) (L₀ : ℝ)
    (hcover : ∀ t ∈ J, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ a t ω)
    (hL : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T with t ∈ J, a t ω ≤ L₀) :
    μ (⋃ t ∈ J, H t) ≤ μ (⋂ t ∈ J, G t)ᶜ + ENNReal.ofReal L₀ := by
  have h1 : ⋃ t ∈ J, H t = ⋃ t, if t ∈ J then H t else ∅ := by
    ext ω
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨t, by rwa [ite_eq_left ht]⟩, fun ⟨t, h⟩ => by
      by_cases ht : t ∈ J
      · exact ⟨t, ht, by rwa [ite_eq_left ht] at h⟩
      · rw [ite_eq_right ht] at h; exact h.elim⟩
  have h2 : ⋂ t ∈ J, G t = ⋂ t, if t ∈ J then G t else Set.univ := by
    ext ω
    simp only [Set.mem_iInter]
    refine forall_congr' fun t => ?_
    by_cases ht : t ∈ J <;> simp [ht]
  rw [h1, h2]
  refine ledger_ever F _ _ (fun t => ?_) (fun t => ?_) (fun t ω => if t ∈ J then a t ω else 0) L₀ (fun t => ?_)
    fun T => ?_
  · by_cases ht : t ∈ J
    · rw [ite_eq_left ht]; exact hH t
    · rw [ite_eq_right ht]; exact MeasurableSet.empty
  · by_cases ht : t ∈ J
    · rw [ite_eq_left ht]; exact hGm t
    · rw [ite_eq_right ht]; exact MeasurableSet.univ
  · by_cases ht : t ∈ J
    · simpa only [ite_eq_left ht] using hcover t ht
    · simp only [ite_eq_right ht, Set.empty_inter, Set.indicator_empty]
      exact Eventually.of_forall fun ω => by rw [condExp_const (F.le t)]
  · filter_upwards [hL T] with ω h3
    rwa [sum_filter] at h3

/-! ### 3. Allotments fixed in advance -/

/-- **Allotments fixed in advance.** If the allotments do not adapt to the past, the chances are asked only given that
the round is reached: round `t + 1` is reached with chance at most `1 − r` times that of round `t`, and a round that is
reached harms, with the certificates holding, with chance at most `a t`. -/
theorem weighed_account_fixed [IsProbabilityMeasure μ] (E H G : ℕ → Set Ω) (r : ℝ) (hr : r ≤ 1)
    (hreach : ∀ t, μ.real (E (t + 1)) ≤ (1 - r) * μ.real (E t)) (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) (L₀ : ℝ)
    (hcover : ∀ t, μ.real (H t ∩ G t) ≤ a t * μ.real (E t)) (hL : ∀ T, ∑ t ∈ range T, (1 - r) ^ t * a t ≤ L₀) :
    μ (⋃ t, H t) ≤ μ (⋂ t, G t)ᶜ + ENNReal.ofReal L₀ := by
  have h0 : 0 ≤ 1 - r := by linarith
  have h1 : ∀ t, μ.real (E t) ≤ (1 - r) ^ t := fun t => by
    induction t with
    | zero => rw [pow_zero]; exact measureReal_le_one
    | succ t ih => rw [pow_succ']; exact (hreach t).trans (mul_le_mul_of_nonneg_left ih h0)
  refine for_all_time H G L₀ fun T => (sum_le_sum fun t _ => ?_).trans (hL T)
  rw [mul_comm ((1 - r) ^ t)]
  exact (hcover t).trans (mul_le_mul_of_nonneg_left (h1 t) (ha t))

/-! ### 4. A steady charge -/

/-- **A steady charge `a` costs `a / r` for all time.** The weighed charges of a steady allotment sum to `a / r`, and by
any round to less; so an allowance of `a / r` carries it forever, and no smaller one does. -/
theorem steady_charge (a r : ℝ) (ha : 0 ≤ a) (hr0 : 0 < r) (hr1 : r < 1) :
    ∑' t : ℕ, (1 - r) ^ t * a = a / r ∧ ∀ L₀ : ℝ, (∀ T, ∑ t ∈ range T, (1 - r) ^ t * a ≤ L₀) ↔ a / r ≤ L₀ := by
  have h0 : 0 ≤ 1 - r := by linarith
  have h1 : Summable fun t : ℕ => (1 - r) ^ t * a := (summable_geometric_of_lt_one h0 (by linarith)).mul_right a
  have h2 : ∑' t : ℕ, (1 - r) ^ t * a = a / r := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one h0 (by linarith), sub_sub_cancel]
    field_simp
  refine ⟨h2, fun L₀ => ⟨fun h => ?_, fun h T => ?_⟩⟩
  · rw [← h2]; exact h1.tsum_le_of_sum_range_le h
  · exact (h1.sum_le_tsum _ fun t _ => mul_nonneg (pow_nonneg h0 t) ha).trans (h2.le.trans h)

/-! ### 5. The weakened floor -/

/-- (definition) The rounds that are reached: neither a harm nor another end has come before round `t`. -/
def reached (H X : ℕ → Set Ω) (t : ℕ) : Set Ω := {ω | ∀ s < t, ω ∉ H s ∧ ω ∉ X s}

omit mΩ in
/-- (helper) One more round. -/
theorem reached_succ (H X : ℕ → Set Ω) (t : ℕ) :
    reached H X (t + 1) = (reached H X t \ H t) \ ((X t \ H t) ∩ reached H X t) := by
  ext ω
  simp only [reached, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨⟨fun s hs => h s (hs.trans (Nat.lt_succ_self t)), (h t (Nat.lt_succ_self t)).1⟩,
      fun h1 => (h t (Nat.lt_succ_self t)).2 h1.1.1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩ s hs
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h4 | rfl
    · exact h1 s h4
    · exact ⟨h2, fun h5 => h3 ⟨⟨h5, h2⟩, h1⟩⟩

omit mΩ in
/-- (helper) Whether a round is reached is measurable. -/
theorem measurableSet_reached {m : MeasurableSpace Ω} (H X : ℕ → Set Ω) (t : ℕ)
    (hH : ∀ s < t, MeasurableSet[m] (H s)) (hX : ∀ s < t, MeasurableSet[m] (X s)) :
    MeasurableSet[m] (reached H X t) := by
  have h1 : reached H X t = ⋂ s ∈ Set.Iio t, (H s)ᶜ ∩ (X s)ᶜ := by
    ext ω; simp [reached]
  rw [h1]
  exact MeasurableSet.biInter (Set.to_countable _) fun s hs => (hH s hs).compl.inter (hX s hs).compl

/-- (helper) The recursion of the floor, on numbers: `ρ t` is the chance that round `t` is reached and `h t` that it is
reached and harms. -/
theorem floor_numbers (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (p : ℕ → ℝ) (hp0 : p 0 = 0)
    (hp : ∀ n, p (n + 1) = q + (1 - q) * (1 - r) * p n) (ρ h : ℕ → ℝ)
    (hq : ∀ t, q * ρ t ≤ h t) (hr : ∀ t, (1 - r) * (ρ t - h t) ≤ ρ (t + 1)) (n : ℕ) :
    (0 ≤ p n ∧ p n ≤ 1) ∧ ∀ t, p n * ρ t ≤ ∑ s ∈ range n, h (t + s) := by
  induction n with
  | zero => exact ⟨by rw [hp0]; norm_num, fun t => by simp [hp0]⟩
  | succ n ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := ih
    have h4 : 0 ≤ (1 - q) * (1 - r) := mul_nonneg (by linarith) (by linarith)
    have h5 : (1 - q) * (1 - r) ≤ 1 - q := mul_le_of_le_one_right (by linarith) (by linarith)
    refine ⟨⟨by rw [hp]; exact add_nonneg hq0 (mul_nonneg h4 h1), ?_⟩, fun t => ?_⟩
    · rw [hp]
      linarith [mul_le_of_le_one_right h4 h2]
    · have h6 := h3 (t + 1)
      have h7 : ∑ s ∈ range (n + 1), h (t + s) = h t + ∑ s ∈ range n, h (t + 1 + s) := by
        rw [sum_range_succ', add_zero, add_comm]
        exact congrArg _ (sum_congr rfl fun s _ => by rw [add_right_comm, add_assoc])
      have h8 := mul_le_mul_of_nonneg_left (hr t) h1
      have h9 : 0 ≤ 1 - p n * (1 - r) := by
        have : p n * (1 - r) ≤ 1 * 1 := mul_le_mul h2 (by linarith) (by linarith) zero_le_one
        linarith
      have h10 := mul_le_mul_of_nonneg_left (hq t) h9
      rw [h7, hp]
      have h11 : (q + (1 - q) * (1 - r) * p n) * ρ t =
          (1 - p n * (1 - r)) * (q * ρ t) + p n * (1 - r) * ρ t := by ring
      rw [h11]
      nlinarith

/-- (helper) The recursion in closed form, and its limit. -/
theorem floor_closed (q r : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 < q + r - q * r ∧ (∀ n : ℕ, q / (q + r - q * r) * (1 - ((1 - q) * (1 - r)) ^ (n + 1)) =
      q + (1 - q) * (1 - r) * (q / (q + r - q * r) * (1 - ((1 - q) * (1 - r)) ^ n))) ∧
      Tendsto (fun n : ℕ => q / (q + r - q * r) * (1 - ((1 - q) * (1 - r)) ^ n)) atTop (𝓝 (q / (q + r - q * r))) := by
  have h0 : 0 < q + r - q * r := by nlinarith [mul_nonneg hr0 (sub_nonneg.2 hq1)]
  have h1 : (1 - q) * (1 - r) = 1 - (q + r - q * r) := by ring
  refine ⟨h0, fun n => ?_, ?_⟩
  · have h2 : q / (q + r - q * r) * (q + r - q * r) = q := div_mul_cancel₀ q h0.ne'
    rw [pow_succ, h1]
    linear_combination h2
  · have h3 : Tendsto (fun n : ℕ => ((1 - q) * (1 - r)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (by linarith) (by linarith)) (by linarith)
    simpa using (h3.const_sub 1).const_mul (q / (q + r - q * r))

/-- **The weakened floor, by round `n`.** Let a round that is reached harm with chance at least `q > 0`, and let one
that is reached and does not harm bring another end with chance at most `r`; both chances are given only that the round
is reached. Then the chance of a harm within `n` rounds is at least `q / (q + r − q r) (1 − ((1 − q) (1 − r)) ^ n)`,
the `p n` with `p 0 = 0` and `p (n + 1) = q + (1 − q) (1 − r) p n`. -/
theorem floor_within [IsProbabilityMeasure μ] (H X : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t))
    (hX : ∀ t, MeasurableSet (X t)) (q r : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hq : ∀ t, q * μ.real (reached H X t) ≤ μ.real (H t ∩ reached H X t))
    (hr : ∀ t, μ.real ((X t \ H t) ∩ reached H X t) ≤ r * μ.real (reached H X t \ H t)) (n : ℕ) :
    q / (q + r - q * r) * (1 - ((1 - q) * (1 - r)) ^ n) ≤ μ.real {ω | ∃ t < n, ω ∈ H t ∧ ω ∈ reached H X t} := by
  have hR : ∀ t, MeasurableSet (reached H X t) := fun t => measurableSet_reached H X t (fun s _ => hH s) fun s _ => hX s
  have h1 : ∀ t, μ.real (reached H X t \ H t) = μ.real (reached H X t) - μ.real (H t ∩ reached H X t) := fun t => by
    rw [← measureReal_inter_add_sdiff (s := reached H X t) (hH t), Set.inter_comm]; ring
  have h2 := (floor_numbers q r hq0.le hq1 hr0 hr1 (fun n => q / (q + r - q * r) * (1 - ((1 - q) * (1 - r)) ^ n))
    (by simp) (floor_closed q r hq0 hq1 hr0 hr1).2.1
    (fun t => μ.real (reached H X t)) (fun t => μ.real (H t ∩ reached H X t)) hq (fun t => ?_) n).2 0
  · have h3 : μ.real (reached H X 0) = 1 := by
      have : reached H X 0 = Set.univ := by ext ω; simp [reached]
      rw [this, probReal_univ]
    rw [h3, mul_one] at h2
    simp only [zero_add] at h2
    refine h2.trans (le_of_eq ?_)
    have h4 : {ω | ∃ t < n, ω ∈ H t ∧ ω ∈ reached H X t} = ⋃ t ∈ range n, H t ∩ reached H X t := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, Set.mem_inter_iff, exists_prop]
    rw [h4, measureReal_biUnion_finset (fun s _ t _ hst => ?_) fun t _ => (hH t).inter (hR t)]
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨hs, hs'⟩ ⟨ht, ht'⟩
    rcases lt_or_gt_of_ne hst with h5 | h5
    · exact (ht' s h5).1 hs
    · exact (hs' t h5).1 ht
  · have h5 : (X t \ H t) ∩ reached H X t ⊆ reached H X t \ H t := fun ω hω => ⟨hω.2, hω.1.2⟩
    change (1 - r) * (μ.real (reached H X t) - μ.real (H t ∩ reached H X t)) ≤ μ.real (reached H X (t + 1))
    rw [reached_succ, measureReal_sdiff h5 (((hX t).diff (hH t)).inter (hR t)), ← h1]
    linarith [hr t]

/-- **The weakened floor.** Under the premises of `floor_within`, the chance of a harm, ever, is at least
`q / (q + r − q r)`. -/
theorem weakened_floor [IsProbabilityMeasure μ] (H X : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t))
    (hX : ∀ t, MeasurableSet (X t)) (q r : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hq : ∀ t, q * μ.real (reached H X t) ≤ μ.real (H t ∩ reached H X t))
    (hr : ∀ t, μ.real ((X t \ H t) ∩ reached H X t) ≤ r * μ.real (reached H X t \ H t)) :
    q / (q + r - q * r) ≤ μ.real {ω | ∃ t, ω ∈ H t ∧ ω ∈ reached H X t} := by
  refine le_of_tendsto' (floor_closed q r hq0 hq1 hr0 hr1).2.2 fun n => ?_
  refine (floor_within H X hH hX q r hq0 hq1 hr0 hr1 hq hr n).trans (measureReal_mono ?_)
  rintro ω ⟨t, _, h1⟩
  exact ⟨t, h1⟩

/-- **The weakened floor, with the chances given every past.** If, given every past at which a round is reached, the
round harms with chance at least `q`, and brings another end without a harm with chance at most `r` times the chance
that it does not harm, the chance of a harm, ever, is at least `q / (q + r − q r)`. -/
theorem weakened_floor_every_past [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H X : ℕ → Set Ω)
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (hX : ∀ t, MeasurableSet[F (t + 1)] (X t)) (q r : ℝ) (hq0 : 0 < q)
    (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hq : ∀ t, ∀ᵐ ω ∂μ, ω ∈ reached H X t → q ≤ (μ⟦H t|F t⟧) ω)
    (hr : ∀ t, ∀ᵐ ω ∂μ, ω ∈ reached H X t → (μ⟦X t \ H t|F t⟧) ω ≤ r * (μ⟦(H t)ᶜ|F t⟧) ω) :
    q / (q + r - q * r) ≤ μ.real {ω | ∃ t, ω ∈ H t ∧ ω ∈ reached H X t} := by
  have hHm : ∀ t, MeasurableSet (H t) := fun t => F.le _ _ (hH t)
  have hXm : ∀ t, MeasurableSet (X t) := fun t => F.le _ _ (hX t)
  have hR : ∀ t, MeasurableSet[F t] (reached H X t) := fun t => measurableSet_reached H X t
    (fun s hs => F.mono (Nat.succ_le_of_lt hs) _ (hH s)) fun s hs => F.mono (Nat.succ_le_of_lt hs) _ (hX s)
  have hR' : ∀ t, MeasurableSet (reached H X t) := fun t => F.le _ _ (hR t)
  have hval : ∀ t (A : Set Ω), MeasurableSet A →
      ∫ ω in reached H X t, (μ⟦A|F t⟧) ω ∂μ = μ.real (A ∩ reached H X t) := fun t A hA => by
    rw [setIntegral_condExp (F.le t) ((integrable_const _).indicator hA) (hR t), integral_indicator hA,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_restrict_apply hA]
  refine weakened_floor H X hHm hXm q r hq0 hq1 hr0 hr1 (fun t => ?_) fun t => ?_
  · rw [← hval t _ (hHm t)]
    have h1 : q * μ.real (reached H X t) = ∫ _ω in reached H X t, q ∂μ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : Integrable (μ⟦H t|F t⟧) μ := integrable_condExp
    rw [h1]
    exact setIntegral_mono_on_ae (integrable_const q).integrableOn h2.integrableOn (hR' t) (hq t)
  · have h1 : reached H X t \ H t = (H t)ᶜ ∩ reached H X t := by rw [Set.inter_comm]; rfl
    rw [h1, ← hval t _ ((hXm t).diff (hHm t)), ← hval t _ (hHm t).compl, ← integral_const_mul]
    have h2 : Integrable (μ⟦X t \ H t|F t⟧) μ := integrable_condExp
    have h3 : Integrable (μ⟦(H t)ᶜ|F t⟧) μ := integrable_condExp
    exact setIntegral_mono_on_ae h2.integrableOn (h3.const_mul r).integrableOn (hR' t) (hr t)

/-- **At `r = 0` harm is certain,** and the number `q / (q + r − q r)` is the fixed point of the recursion: it rises
with `q` and falls with `r`. -/
theorem floor_certain (q r : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    q / (q + 0 - q * 0) = 1 ∧ (∀ x : ℝ, x = q + (1 - q) * (1 - r) * x ↔ x = q / (q + r - q * r)) ∧
      (∀ q' r' : ℝ, q ≤ q' → q' ≤ 1 → 0 ≤ r' → r' ≤ r → q / (q + r - q * r) ≤ q' / (q' + r' - q' * r')) := by
  have h0 := (floor_closed q r hq0 hq1 hr0 hr1).1
  refine ⟨by rw [mul_zero, sub_zero, add_zero, div_self hq0.ne'], fun x => ?_, fun q' r' h1 h2 h3 h4 => ?_⟩
  · rw [eq_div_iff h0.ne']
    constructor <;> intro h <;> linarith
  · have h5 := (floor_closed q' r' (by linarith) h2 h3 (by linarith)).1
    rw [div_le_div_iff₀ h0 h5]
    -- `q r' (1 − q') ≤ q' r (1 − q)`
    have h6 : q * (r' * (1 - q')) ≤ q' * (r * (1 - q)) :=
      mul_le_mul h1 (mul_le_mul h4 (by linarith) (by linarith) hr0) (mul_nonneg h3 (by linarith)) (by linarith)
    linarith

/-! ### 6. Failing closed -/

/-- **Failing closed.** `D t` is a first failure of the structure in round `t`, so at most one of the `D t` comes, and
`M t` one that goes unnoticed. If in every round, given the past, a missed failure has at most `ζ` times the chance of a
failure, the chance that a failure is ever missed is at most `ζ` times the chance that one ever comes, so at most `ζ`,
for all time and whatever the chances of failure are. -/
theorem missed_failure [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D M : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet (D t)) (hM : ∀ t, MeasurableSet (M t)) (hdis : Pairwise fun s t => Disjoint (D s) (D t))
    (ζ : ℝ) (hζ : 0 ≤ ζ) (h : ∀ t, ∀ᵐ ω ∂μ, (μ⟦M t|F t⟧) ω ≤ ζ * (μ⟦D t|F t⟧) ω) :
    μ (⋃ t, M t) ≤ ENNReal.ofReal ζ * μ (⋃ t, D t) ∧ μ (⋃ t, M t) ≤ ENNReal.ofReal ζ := by
  have h0 : ∀ (A : Set Ω) (t : ℕ), MeasurableSet A → ∫ ω, (μ⟦A|F t⟧) ω ∂μ = μ.real A := fun A t hA => by
    rw [integral_condExp (F.le t), integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  have h1 : ∀ t, μ (M t) ≤ ENNReal.ofReal ζ * μ (D t) := fun t => by
    have h2 : Integrable (μ⟦M t|F t⟧) μ := integrable_condExp
    have h3 : Integrable (μ⟦D t|F t⟧) μ := integrable_condExp
    have h4 := integral_mono_ae h2 (h3.const_mul ζ) (h t)
    rw [h0 _ t (hM t), integral_const_mul, h0 _ t (hD t)] at h4
    rw [← ofReal_measureReal (measure_ne_top μ (M t)), ← ofReal_measureReal (measure_ne_top μ (D t)),
      ← ENNReal.ofReal_mul hζ]
    exact ENNReal.ofReal_le_ofReal h4
  have h5 : μ (⋃ t, M t) ≤ ENNReal.ofReal ζ * μ (⋃ t, D t) := by
    rw [measure_iUnion hdis hD, ← ENNReal.tsum_mul_left]
    exact (measure_iUnion_le _).trans (tsum_le_tsum h1)
  exact ⟨h5, h5.trans (mul_le_of_le_one_right' prob_le_one)⟩

/-- **Over `k` starts.** If work starts at most `k` times, each time with the structure whole, the chance that a
failure is ever missed is at most `k ζ`. -/
theorem missed_failure_starts [IsProbabilityMeasure μ] (k : ℕ) (M : ℕ → ℕ → Set Ω) (ζ : ℝ)
    (h : ∀ i < k, μ (⋃ t, M i t) ≤ ENNReal.ofReal ζ) :
    μ (⋃ i ∈ range k, ⋃ t, M i t) ≤ k * ENNReal.ofReal ζ := by
  refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum fun i hi => h i (mem_range.1 hi)).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]

/-! ### 7. The worked figures -/

/-- **What the account carries.** At `L₀ = 9 / 1000`, a chance of another end of `1 / 1000` a round carries `9 · 10⁻⁶` a
round forever, a tenth of `9 · 10⁻⁵`; a chance of one in a thousand a year, a round being a day, carries `2.5 · 10⁻⁸`,
less than a three-thousandth of it. -/
theorem worked_carried (L r : ℝ) (hL : L = 9 / 1000) (hr : r = 1 / 1000 / 365.25) :
    L * (1 / 1000) = 9 / 100000 / 10 ∧ |L * r - 25 / 10 ^ 9| ≤ 5 / 10 ^ 10 ∧ L * r < 9 / 100000 / 3000 := by
  subst hL hr
  rw [abs_le]
  norm_num

/-- **What two floors become.** At a chance of another end of one in a thousand a year, a round being a day, a floor of
`6 · 10⁻⁵` a round brings a harm with chance `0.956`, and one of `1.21 · 10⁻⁸` with chance `0.004`. -/
theorem worked_floors (f : ℝ → ℝ) (r : ℝ) (hr : r = 1 / 1000 / 365.25) (hf : f = fun q => q / (q + r - q * r)) :
    |f (6 / 100000) - 956 / 1000| ≤ 5 / 10000 ∧ |f (121 / 10 ^ 10) - 4 / 1000| ≤ 5 / 10000 := by
  subst hf hr
  rw [abs_le, abs_le]
  norm_num

end Veil.WeighedAccount
