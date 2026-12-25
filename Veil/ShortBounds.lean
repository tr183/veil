/- veil: release 57, short bounds that the catalog uses, bounds 1, 9, and 10. PROOFS, 23 December 2026.
The statements are those of statements/ShortBounds_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`. -/
import Mathlib
import Veil.TopSum
import Veil.ReleaseCharge
import Veil.CaptureHorizon

/-!
# Veil.ShortBounds: a certificate of the checks that fails, a capture that seats others, work labeled low

Section S5.13 of the supplement, short bounds (1), (10), and (9), in this order.

**(1) A certificate of the checks that fails.** A `ClassLedger` charges the units of each class `j` at an escape level
that is never below `ῑ_j ∈ (0, 1]`, and its charges stay within `L₀` on every path. `Covered` is premise (H) unit by
unit: at most the level charged escapes where the class's certificates hold, and at most a cap (`1`) where they are
false.
1. `false_certificates`: `L₀ + δ' + ∑ δ_j min(1, L₀ (1 − ῑ_j)/ῑ_j)`, for any dependence between the failures, which
   may come and go from round to round. `shared_certificates`: a certificate that several classes share counts in
   each. `shared_certificate_once`, beside the text and sharper: it need count only once, at the least `ῑ_j` of the
   classes that rest on it; `once_le_each` compares the two.
2. `every_certificate_false`: `L₀/min_j ῑ_j + δ'`, whichever certificates of the checks are false.
3. `found_and_closed`: a class whose false certificate is found with chance at least `w_j` a round, and that is closed
   at most `l_j` rounds later, adds at most `δ_j γ (1 − ῑ_j) T̄_j (1/w_j + l_j)`.
4. `one_count`, "The same for one count": a class certified by one count of `n` clean draws adds at most the chance of
   a clean count times `L₀ (x − s̄)(1 − ρ²)/ῑ`; `count_peak`: its most over `x`, and the `x` that attains it.
5. `own_rise_covered`, `every_certificate_false_own_rise`, beside the text: the parties' own hazards need not be
   certified apart from the checks as long as they rise to at most `1/ῑ_j` times what is charged where the
   certificates are false.

**(10) Work labeled low.** `labeled_low_le`, the bound; `labeled_low_attained`, that work of the high class attains
it, at every exposure and every share; `pooled_charge_too_low`, that charging the pooled share by the unit is too low
wherever some of the exposure lies outside the `m` largest parties; `own_share_covered`, that it is enough where the
share was bounded on each party's own work.

**(9) A capture that seats others.** `seated_capture_charge`, for all time, and `seated_capture_over_horizon`, over the
first `T` rounds as in Proposition 10.24(e). The recorded relation is closed under chains by `Relation.ReflTransGen`.

Premises, not proved here: premise (H) unit by unit, with the levels as certified; the chances `δ_j`, `δ'`, `π_f`, and
`h_g`; that every tie by which one function seats another is recorded. Controls: `Veil.ShortBoundsControls`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Veil.ShortBounds

/-! ## 1. A certificate of the checks that fails (Section S5.13, short bound 1) -/

section Core
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) **The sum over the rounds.** In round `t`, given `info t`, a harm while the other premises hold has
chance at most a stated charge `s t` and, for each class `j` whose certificates are false, an excess `x j t`. Each
class is counted either by the chance that its certificates are ever false, or by its mean total excess where they
are. -/
theorem ever_le [IsProbabilityMeasure μ] {J : Type*} [Fintype J] (info : ℕ → MeasurableSpace Ω)
    (hinfo : ∀ t, info t ≤ mΩ) (S D : ℕ → Set Ω) (hS : ∀ t, MeasurableSet (S t)) (hD : ∀ t, MeasurableSet (D t))
    (B : J → ℕ → Set Ω) (hB : ∀ j t, MeasurableSet[info t] (B j t)) (s : ℕ → Ω → ℝ) (x : J → ℕ → Ω → ℝ)
    (hs : ∀ t, Measurable (s t)) (hx : ∀ j t, Measurable (x j t)) (hs0 : ∀ t ω, 0 ≤ s t ω) (hx0 : ∀ j t ω, 0 ≤ x j t ω)
    (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ⟦S t ∩ (D t)ᶜ|info t⟧) ω ≤ s t ω + ∑ j, (B j t).indicator (x j t) ω)
    (L₀ δ' : ℝ) (hL : ∀ ω T, ∑ t ∈ range T, s t ω ≤ L₀) (hδ : μ.real (⋃ t, D t) ≤ δ') (c : J → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hcl : ∀ j, μ (⋃ t, B j t) ≤ ENNReal.ofReal (c j) ∨
      ∑' t, ∫⁻ ω in B j t, ENNReal.ofReal (x j t ω) ∂μ ≤ ENNReal.ofReal (c j)) :
    μ.real (⋃ t, S t) ≤ L₀ + δ' + ∑ j, c j := by
  classical
  set K : Finset J := univ.filter fun j => μ (⋃ t, B j t) ≤ ENNReal.ofReal (c j) with hK
  have hL0 : 0 ≤ L₀ := by
    obtain ⟨ω⟩ := μ.nonempty_of_neZero
    simpa using hL ω 0
  have hδ0 : 0 ≤ δ' := measureReal_nonneg.trans hδ
  set G : ℕ → Set Ω := fun t => ⋂ j ∈ K, (B j t)ᶜ with hG
  have hGm : ∀ t, MeasurableSet[info t] (G t) := fun t =>
    Finset.measurableSet_biInter _ fun j _ => (hB j t).compl
  have hBm : ∀ j t, MeasurableSet (B j t) := fun j t => hinfo t _ (hB j t)
  have hsub : (⋃ t, S t) ⊆ (⋃ t, D t) ∪ ((⋃ j ∈ K, ⋃ t, B j t) ∪ ⋃ t, S t ∩ (D t)ᶜ ∩ G t) := by
    intro ω hω
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hω
    by_cases h1 : ω ∈ D t
    · exact Or.inl (Set.mem_iUnion.mpr ⟨t, h1⟩)
    · by_cases h2 : ω ∈ G t
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨t, ⟨ht, h1⟩, h2⟩))
      · simp only [hG, Set.mem_iInter, not_forall] at h2
        obtain ⟨j, hj, h3⟩ := h2
        exact Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨j, hj, Set.mem_iUnion.mpr ⟨t, not_not.mp h3⟩⟩))
  -- one round
  have hround : ∀ t, μ (S t ∩ (D t)ᶜ ∩ G t) ≤ ∫⁻ ω, ENNReal.ofReal (s t ω) ∂μ +
      ∑ j ∈ Kᶜ, ∫⁻ ω in B j t, ENNReal.ofReal (x j t ω) ∂μ := fun t => by
    refine (ReleaseCharge.event_le_charge (hinfo t) _ _ ((hS t).inter (hD t).compl) (hGm t) _
      ((hcover t).mono fun ω h _ => h)).trans ?_
    have h1 : ∀ ω, ENNReal.ofReal ((G t).indicator (fun ω => s t ω + ∑ j, (B j t).indicator (x j t) ω) ω) ≤
        ENNReal.ofReal (s t ω) + ∑ j ∈ Kᶜ, (B j t).indicator (fun ω => ENNReal.ofReal (x j t ω)) ω := fun ω => by
      by_cases hω : ω ∈ G t
      · rw [Set.indicator_of_mem hω]
        have h2 : ∑ j, (B j t).indicator (x j t) ω = ∑ j ∈ Kᶜ, (B j t).indicator (x j t) ω := by
          refine (sum_subset (subset_univ _) fun j _ hj => ?_).symm
          have h3 : j ∈ K := by simpa using hj
          exact Set.indicator_of_notMem (Set.mem_iInter₂.mp hω j h3) _
        have h0 : ∀ j ∈ Kᶜ, 0 ≤ (B j t).indicator (x j t) ω := fun j _ =>
          Set.indicator_nonneg (fun ω _ => hx0 j t ω) ω
        rw [h2, ENNReal.ofReal_add (hs0 t ω) (sum_nonneg h0), ENNReal.ofReal_sum_of_nonneg h0]
        refine add_le_add le_rfl (sum_le_sum fun j _ => le_of_eq ?_)
        by_cases h4 : ω ∈ B j t <;> simp [h4]
      · rw [Set.indicator_of_notMem hω, ENNReal.ofReal_zero]; exact zero_le
    refine (lintegral_mono h1).trans (le_of_eq ?_)
    rw [lintegral_add_left (hs t).ennreal_ofReal, lintegral_finsetSum _ fun j _ =>
      (hx j t).ennreal_ofReal.indicator (hBm j t)]
    congr 1
    exact sum_congr rfl fun j _ => lintegral_indicator (hBm j t) _
  have hsum : ∑' t, ∫⁻ ω, ENNReal.ofReal (s t ω) ∂μ ≤ ENNReal.ofReal L₀ := by
    rw [← lintegral_tsum fun t => (hs t).ennreal_ofReal.aemeasurable]
    calc ∫⁻ ω, ∑' t, ENNReal.ofReal (s t ω) ∂μ ≤ ∫⁻ _ω, ENNReal.ofReal L₀ ∂μ := by
          refine lintegral_mono fun ω => ENNReal.tsum_le_of_sum_range_le fun T => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hs0 t ω]
          exact ENNReal.ofReal_le_ofReal (hL ω T)
      _ = ENNReal.ofReal L₀ := by simp
  have h1 : μ (⋃ t, S t) ≤ ENNReal.ofReal (L₀ + δ' + ∑ j, c j) := by
    calc μ (⋃ t, S t) ≤ μ (⋃ t, D t) + (∑ j ∈ K, μ (⋃ t, B j t) + ∑' t, μ (S t ∩ (D t)ᶜ ∩ G t)) := by
          refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
          exact (measure_union_le _ _).trans (add_le_add (measure_biUnion_finset_le _ _) (measure_iUnion_le _))
      _ ≤ ENNReal.ofReal δ' + (∑ j ∈ K, ENNReal.ofReal (c j) +
            (ENNReal.ofReal L₀ + ∑ j ∈ Kᶜ, ENNReal.ofReal (c j))) := by
          refine add_le_add ?_ (add_le_add (sum_le_sum fun j hj => (mem_filter.mp hj).2) ?_)
          · rw [← ofReal_measureReal (μ := μ) (s := ⋃ t, D t)]; exact ENNReal.ofReal_le_ofReal hδ
          · refine (tsum_le_tsum hround).trans ?_
            rw [tsum_add, Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
            refine add_le_add hsum (sum_le_sum fun j hj => (hcl j).resolve_left fun h => ?_)
            exact (mem_compl.mp hj) (mem_filter.mpr ⟨mem_univ j, h⟩)
      _ = ENNReal.ofReal (L₀ + δ' + ∑ j, c j) := by
          rw [ENNReal.ofReal_add (add_nonneg hL0 hδ0) (sum_nonneg fun j _ => hc j), ENNReal.ofReal_add hL0 hδ0,
            ENNReal.ofReal_sum_of_nonneg fun j _ => hc j, ← sum_add_sum_compl K]
          ring
  have h2 : 0 ≤ L₀ + δ' + ∑ j, c j := add_nonneg (add_nonneg hL0 hδ0) (sum_nonneg fun j _ => hc j)
  exact ENNReal.toReal_le_of_le_ofReal h2 h1

/-- (helper) A class whose excess adds up to at most `r` on every path adds at most `r` times the chance that its
certificates are ever false. -/
theorem excess_le_chance [IsFiniteMeasure μ] (B : ℕ → Set Ω) (x : ℕ → Ω → ℝ)
    (hx : ∀ t, Measurable (x t)) (hx0 : ∀ t ω, 0 ≤ x t ω) (r δ : ℝ) (hr0 : 0 ≤ r)
    (hr : ∀ ω T, ∑ t ∈ range T, x t ω ≤ r) (hδ : μ.real (⋃ t, B t) ≤ δ) :
    ∑' t, ∫⁻ ω in B t, ENNReal.ofReal (x t ω) ∂μ ≤ ENNReal.ofReal (δ * r) := by
  have hδ0 : 0 ≤ δ := measureReal_nonneg.trans hδ
  calc ∑' t, ∫⁻ ω in B t, ENNReal.ofReal (x t ω) ∂μ ≤ ∑' t, ∫⁻ ω in ⋃ t, B t, ENNReal.ofReal (x t ω) ∂μ :=
        tsum_le_tsum fun t => lintegral_mono_set (Set.subset_iUnion B t)
    _ = ∫⁻ ω in ⋃ t, B t, ∑' t, ENNReal.ofReal (x t ω) ∂μ :=
        (lintegral_tsum fun t => (hx t).ennreal_ofReal.aemeasurable).symm
    _ ≤ ∫⁻ _ω in ⋃ t, B t, ENNReal.ofReal r ∂μ := by
        refine lintegral_mono fun ω => ENNReal.tsum_le_of_sum_range_le fun T => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hx0 t ω]
        exact ENNReal.ofReal_le_ofReal (hr ω T)
    _ = ENNReal.ofReal r * μ (⋃ t, B t) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal r * ENNReal.ofReal δ := by
        refine mul_le_mul_right ?_ _
        rw [← ofReal_measureReal (μ := μ) (s := ⋃ t, B t)]; exact ENNReal.ofReal_le_ofReal hδ
    _ = ENNReal.ofReal (δ * r) := by rw [mul_comm δ, ENNReal.ofReal_mul hr0]

end Core

section Classes
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ι J : Type} [Fintype ι] [Fintype J]

/-- (definition) **A ledger whose charge reads classes of units, with their certificates (Section S5.13(1)).** In
round `t` party `p` runs the exposure `e t j p` in class `j`, whose units are charged at the escape level `lev t j p`,
never below `ib j` (the text's `ῑ_j`, in `(0, 1]`). `u t p` is the party's own hazard a unit, `γ` the potency, `m` the
adversary's parties. `S t` is a severe harm through the bottleneck in round `t`; `B j t`, that the certificates of
class `j` are false in round `t`; `D t`, that some other premise has failed by round `t`. `info t` is what is given in
round `t`: what the bottleneck has observed and which certificates of the checks are false. `L₀` is the allowance. -/
structure ClassLedger (μ : Measure Ω) (ι J : Type) [Fintype ι] [Fintype J] where
  /-- the potency -/
  γ : ℝ
  /-- the number of the adversary's parties -/
  m : ℕ
  /-- the exposures of a round, by class and party -/
  e : ℕ → J → ι → Ω → ℝ
  /-- the escape levels charged -/
  lev : ℕ → J → ι → Ω → ℝ
  /-- the least level that a class is ever charged -/
  ib : J → ℝ
  /-- the parties' own hazards a unit -/
  u : ℕ → ι → Ω → ℝ
  /-- the allowance -/
  L₀ : ℝ
  /-- a severe harm through the bottleneck in a round -/
  S : ℕ → Set Ω
  /-- some other premise has failed -/
  D : ℕ → Set Ω
  /-- the certificates of a class are false in a round -/
  B : J → ℕ → Set Ω
  /-- what is given in a round -/
  info : ℕ → MeasurableSpace Ω
  /-- the chance that the certificates of a class are ever false -/
  δ : J → ℝ
  /-- the chance that some other premise ever fails -/
  δ' : ℝ
  /-- the potency, the exposures, and the own hazards are at least `0`, and the parties of the adversary among the
parties -/
  γ_nonneg : 0 ≤ γ
  m_le : m ≤ Fintype.card ι
  e_nonneg : ∀ t j p ω, 0 ≤ e t j p ω
  u_nonneg : ∀ t p ω, 0 ≤ u t p ω
  /-- a level is never below the least of its class, which lies in `(0, 1]` -/
  ib_pos : ∀ j, 0 < ib j
  ib_le_one : ∀ j, ib j ≤ 1
  lev_ge : ∀ t j p ω, ib j ≤ lev t j p ω
  /-- everything is measurable; what is given in a round tells which certificates are false -/
  e_meas : ∀ t j p, Measurable (e t j p)
  lev_meas : ∀ t j p, Measurable (lev t j p)
  u_meas : ∀ t p, Measurable (u t p)
  S_meas : ∀ t, MeasurableSet (S t)
  D_meas : ∀ t, MeasurableSet (D t)
  info_le : ∀ t, info t ≤ mΩ
  B_info : ∀ j t, MeasurableSet[info t] (B j t)
  /-- the certificates of class `j` are ever false with chance at most `δ j` -/
  false_le : ∀ j, μ.real (⋃ t, B j t) ≤ δ j
  /-- another premise ever fails with chance at most `δ'` -/
  other_le : μ.real (⋃ t, D t) ≤ δ'
  /-- the charges, `charge` below, stay within the allowance on every path -/
  spend : ∀ ω T, ∑ t ∈ range T, (γ * topSum m (fun p => ∑ j, lev t j p ω * e t j p ω) +
    ∑ p, u t p ω * ∑ j, e t j p ω) ≤ L₀

/-- (definition) **The charge of round `t`**: `γ Top_m` of the exposures, each times its level, plus `∑ u_p e_p`. -/
noncomputable def ClassLedger.charge (X : ClassLedger μ ι J) (t : ℕ) (ω : Ω) : ℝ :=
  X.γ * topSum X.m (fun p => ∑ j, X.lev t j p ω * X.e t j p ω) + ∑ p, X.u t p ω * ∑ j, X.e t j p ω

/-- (definition) **The true hazard of a round, premise (H) unit by unit.** In every round there are at most `m`
parties of the adversary, `A ω`, and chances of escape `esc`: at most the level charged where the certificates of the
class hold, and at most `cap j` where they are false (`1` when nothing else is known). Given `info t`, a severe harm
through the bottleneck while every other premise holds has chance at most `γ` times the adversary's exposure that
escapes, plus the parties' own hazards, `v t j p` a unit in class `j`. Own hazards certified apart from the checks are
the charged `u`, whichever certificates of the checks are false. -/
def ClassLedger.Covered (X : ClassLedger μ ι J) (cap : J → ℝ) (v : ℕ → J → ι → Ω → ℝ) : Prop :=
  ∀ t, ∃ (A : Ω → Finset ι) (esc : J → ι → Ω → ℝ), (∀ ω, (A ω).card ≤ X.m) ∧
    (∀ j p ω, ω ∉ X.B j t → esc j p ω ≤ X.lev t j p ω) ∧ (∀ j p ω, ω ∈ X.B j t → esc j p ω ≤ cap j) ∧
      ∀ᵐ ω ∂μ, (μ⟦X.S t ∩ (X.D t)ᶜ|X.info t⟧) ω ≤
        X.γ * ∑ p ∈ A ω, ∑ j, esc j p ω * X.e t j p ω + ∑ p, ∑ j, v t j p ω * X.e t j p ω

/-- (helper) A coalition of at most `m` parties holds at most `Top_m`. -/
theorem coalition_le_topSum {m : ℕ} (hm : m ≤ Fintype.card ι) {e : ι → ℝ} (he : ∀ p, 0 ≤ e p) {A : Finset ι}
    (hA : A.card ≤ m) : ∑ p ∈ A, e p ≤ topSum m e := by
  classical
  obtain ⟨A', h1, h2⟩ := Finset.exists_superset_card_eq hA hm
  exact (sum_le_sum_of_subset_of_nonneg h1 fun p _ _ => he p).trans (le_topSum m e A' h2)

/-- (helper) `Top_m` of exposures that are at least `0` is at least `0`. -/
theorem topSum_nonneg {m : ℕ} (hm : m ≤ Fintype.card ι) {e : ι → ℝ} (he : ∀ p, 0 ≤ e p) : 0 ≤ topSum m e := by
  simpa using coalition_le_topSum hm he (A := ∅) (by simp)

/-- (helper) `Top_m` of measurable exposures is measurable. -/
theorem measurable_topSum (m : ℕ) {f : ι → Ω → ℝ} (hf : ∀ p, Measurable (f p)) :
    Measurable fun ω => topSum m fun p => f p ω := by
  unfold topSum
  by_cases h : ((univ : Finset ι).powersetCard m).Nonempty
  · simp only [h, dite_true]
    have h1 : (fun ω => ((univ : Finset ι).powersetCard m).sup' h fun A => ∑ p ∈ A, f p ω) =
        ((univ : Finset ι).powersetCard m).sup' h fun A ω => ∑ p ∈ A, f p ω := by
      funext ω; rw [Finset.sup'_apply]
    rw [h1]
    exact Finset.measurable_sup' h fun A _ => Finset.measurable_sum A fun p _ => hf p
  · simp only [h, dite_false]; exact measurable_const

variable (X : ClassLedger μ ι J)

/-- (helper) The charge is measurable. -/
theorem charge_measurable (t : ℕ) : Measurable (X.charge t) := by
  unfold ClassLedger.charge
  refine ((measurable_topSum X.m fun p => Finset.measurable_sum _ fun j _ =>
    (X.lev_meas t j p).mul (X.e_meas t j p)).const_mul _).add ?_
  exact Finset.measurable_sum _ fun p _ => (X.u_meas t p).mul (Finset.measurable_sum _ fun j _ => X.e_meas t j p)

/-- (helper) What the levels charge is at least `0`. -/
theorem leveled_nonneg (t : ℕ) (ω : Ω) (p : ι) : 0 ≤ ∑ j, X.lev t j p ω * X.e t j p ω := by
  exact sum_nonneg fun j _ => mul_nonneg ((X.ib_pos j).le.trans (X.lev_ge t j p ω)) (X.e_nonneg t j p ω)

/-- (helper) The own hazards charged are at least `0`. -/
theorem own_nonneg (t : ℕ) (ω : Ω) : 0 ≤ ∑ p, X.u t p ω * ∑ j, X.e t j p ω := by
  exact sum_nonneg fun p _ => mul_nonneg (X.u_nonneg t p ω) (sum_nonneg fun j _ => X.e_nonneg t j p ω)

/-- (helper) The charge is at least `0`. -/
theorem charge_nonneg (t : ℕ) (ω : Ω) : 0 ≤ X.charge t ω := by
  exact add_nonneg (mul_nonneg X.γ_nonneg (topSum_nonneg X.m_le (leveled_nonneg X t ω))) (own_nonneg X t ω)

/-- (helper) One class's part of the charge: `γ ῑ_j Top_m(e^j)` and its own hazards are within the charge. -/
theorem class_le_charge (j : J) (t : ℕ) (ω : Ω) :
    X.γ * (X.ib j * topSum X.m fun p => X.e t j p ω) + ∑ p, X.u t p ω * X.e t j p ω ≤ X.charge t ω := by
  classical
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ X.γ_nonneg) (sum_le_sum fun p _ => ?_)
  · rw [← topSum_smul X.m _ _ (X.ib_pos j).le]
    refine topSum_mono X.m _ _ fun p => ?_
    refine (mul_le_mul_of_nonneg_right (X.lev_ge t j p ω) (X.e_nonneg t j p ω)).trans ?_
    exact single_le_sum (f := fun j => X.lev t j p ω * X.e t j p ω) (fun k _ =>
      mul_nonneg ((X.ib_pos k).le.trans (X.lev_ge t k p ω)) (X.e_nonneg t k p ω)) (mem_univ j)
  · exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => X.e t j p ω)
      (fun k _ => X.e_nonneg t k p ω) (mem_univ j)) (X.u_nonneg t p ω)

/-- (definition) What a class whose certificates are false adds to a round at most: with its units escaping with
chance at most `cap j` in place of `ῑ_j`, and its own hazards larger by the share `w j`. -/
noncomputable def ClassLedger.excess (X : ClassLedger μ ι J) (cap w : J → ℝ) (j : J) (t : ℕ) (ω : Ω) : ℝ :=
  X.γ * (max (cap j - X.ib j) 0 * topSum X.m fun p => X.e t j p ω) + w j * ∑ p, X.u t p ω * X.e t j p ω

/-- (helper) The excess is measurable. -/
theorem excess_measurable (cap w : J → ℝ) (j : J) (t : ℕ) : Measurable (X.excess cap w j t) := by
  unfold ClassLedger.excess
  refine (((measurable_topSum X.m fun p => X.e_meas t j p).const_mul _).const_mul _).add ?_
  exact (Finset.measurable_sum _ fun p _ => (X.u_meas t p).mul (X.e_meas t j p)).const_mul _

/-- (helper) The excess is at least `0`. -/
theorem excess_nonneg (cap : J → ℝ) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (j : J) (t : ℕ) (ω : Ω) :
    0 ≤ X.excess cap w j t ω := by
  refine add_nonneg (mul_nonneg X.γ_nonneg (mul_nonneg (le_max_right _ _)
    (topSum_nonneg X.m_le fun p => X.e_nonneg t j p ω))) (mul_nonneg (hw j) ?_)
  exact sum_nonneg fun p _ => mul_nonneg (X.u_nonneg t p ω) (X.e_nonneg t j p ω)

/-- (helper) The true charge of a round is at most the stated one plus the excess of each class whose certificates are
false. -/
theorem covered_le {cap w : J → ℝ} {v : ℕ → J → ι → Ω → ℝ} (h : X.Covered cap v)
    (hv : ∀ t ω, ∑ p, ∑ j, v t j p ω * X.e t j p ω ≤ ∑ p, X.u t p ω * ∑ j, X.e t j p ω +
      ∑ j, (X.B j t).indicator (fun ω => w j * ∑ p, X.u t p ω * X.e t j p ω) ω) (t : ℕ) :
    ∀ᵐ ω ∂μ, (μ⟦X.S t ∩ (X.D t)ᶜ|X.info t⟧) ω ≤
      X.charge t ω + ∑ j, (X.B j t).indicator (X.excess cap w j t) ω := by
  classical
  obtain ⟨A, esc, hA, h1, h2, h3⟩ := h t
  filter_upwards [h3] with ω h3
  refine h3.trans ?_
  have hx : ∀ j, ∀ p, esc j p ω * X.e t j p ω ≤ X.lev t j p ω * X.e t j p ω +
      (X.B j t).indicator (fun ω => max (cap j - X.ib j) 0 * X.e t j p ω) ω := fun j p => by
    by_cases hω : ω ∈ X.B j t
    · rw [Set.indicator_of_mem hω, ← add_mul]
      refine mul_le_mul_of_nonneg_right ((h2 j p ω hω).trans ?_) (X.e_nonneg t j p ω)
      have := X.lev_ge t j p ω
      have := le_max_left (cap j - X.ib j) 0
      linarith
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact mul_le_mul_of_nonneg_right (h1 j p ω hω) (X.e_nonneg t j p ω)
  have hy : ∑ p ∈ A ω, ∑ j, esc j p ω * X.e t j p ω ≤ topSum X.m (fun p => ∑ j, X.lev t j p ω * X.e t j p ω) +
      ∑ j, (X.B j t).indicator (fun ω => max (cap j - X.ib j) 0 * topSum X.m fun p => X.e t j p ω) ω := by
    calc ∑ p ∈ A ω, ∑ j, esc j p ω * X.e t j p ω ≤ ∑ p ∈ A ω, ∑ j, (X.lev t j p ω * X.e t j p ω +
          (X.B j t).indicator (fun ω => max (cap j - X.ib j) 0 * X.e t j p ω) ω) :=
          sum_le_sum fun p _ => sum_le_sum fun j _ => hx j p
      _ = ∑ p ∈ A ω, ∑ j, X.lev t j p ω * X.e t j p ω +
          ∑ j, ∑ p ∈ A ω, (X.B j t).indicator (fun ω => max (cap j - X.ib j) 0 * X.e t j p ω) ω := by
          simp only [sum_add_distrib]
          rw [sum_comm (s := A ω) (t := univ) (f := fun p j =>
            (X.B j t).indicator (fun ω => max (cap j - X.ib j) 0 * X.e t j p ω) ω)]
      _ ≤ _ := by
          refine add_le_add (coalition_le_topSum X.m_le (leveled_nonneg X t ω) (hA ω)) (sum_le_sum fun j _ => ?_)
          by_cases hω : ω ∈ X.B j t
          · simp only [Set.indicator_of_mem hω, ← mul_sum]
            exact mul_le_mul_of_nonneg_left (coalition_le_topSum X.m_le (fun p => X.e_nonneg t j p ω) (hA ω))
              (le_max_right _ _)
          · simp [Set.indicator_of_notMem hω]
  have hz : ∑ j, (X.B j t).indicator (X.excess cap w j t) ω =
      X.γ * ∑ j, (X.B j t).indicator (fun ω => max (cap j - X.ib j) 0 * topSum X.m fun p => X.e t j p ω) ω +
        ∑ j, (X.B j t).indicator (fun ω => w j * ∑ p, X.u t p ω * X.e t j p ω) ω := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hω : ω ∈ X.B j t
    · simp only [Set.indicator_of_mem hω]; rfl
    · simp [Set.indicator_of_notMem hω]
  have h4 := mul_le_mul_of_nonneg_left hy X.γ_nonneg
  rw [mul_add] at h4
  rw [hz]
  unfold ClassLedger.charge
  linarith [hv t ω]

/-- (helper) On every path a class's excess adds up to at most a share of the allowance. -/
theorem excess_total {cap w : J → ℝ} {j : J} {r : ℝ} (hr0 : 0 ≤ r) (hr : max (cap j - X.ib j) 0 ≤ r * X.ib j)
    (hw : w j ≤ r) (ω : Ω) (T : ℕ) : ∑ t ∈ range T, X.excess cap w j t ω ≤ r * X.L₀ := by
  calc ∑ t ∈ range T, X.excess cap w j t ω ≤ ∑ t ∈ range T, r * X.charge t ω := by
        refine sum_le_sum fun t _ => ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (class_le_charge X j t ω) hr0)
        have h1 := topSum_nonneg X.m_le fun p => X.e_nonneg t j p ω
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr h1) X.γ_nonneg
        have h3 : 0 ≤ ∑ p, X.u t p ω * X.e t j p ω :=
          sum_nonneg fun p _ => mul_nonneg (X.u_nonneg t p ω) (X.e_nonneg t j p ω)
        have h4 := mul_le_mul_of_nonneg_right hw h3
        have h5 : r * (X.γ * (X.ib j * topSum X.m fun p => X.e t j p ω) + ∑ p, X.u t p ω * X.e t j p ω) =
            X.γ * (r * X.ib j * topSum X.m fun p => X.e t j p ω) + r * ∑ p, X.u t p ω * X.e t j p ω := by ring
        rw [h5]
        exact add_le_add h2 h4
    _ = r * ∑ t ∈ range T, X.charge t ω := (mul_sum _ _ _).symm
    _ ≤ r * X.L₀ := mul_le_mul_of_nonneg_left (X.spend ω T) hr0

/-- (helper) The chance that a class's certificates are ever false is at least `0`, and so is its bound. -/
theorem false_nonneg (j : J) : 0 ≤ X.δ j := by
  exact measureReal_nonneg.trans (X.false_le j)

/-- (helper) The allowance is at least `0`. -/
theorem allowance_nonneg [IsProbabilityMeasure μ] : 0 ≤ X.L₀ := by
  obtain ⟨ω⟩ := μ.nonempty_of_neZero
  simpa using X.spend ω 0

/-- (helper) One term for each class: the chance that its certificates are ever false, times the smaller of `1` and what
the class can add over all rounds. -/
theorem ever_le_classes [IsProbabilityMeasure μ] {cap w : J → ℝ} {v : ℕ → J → ι → Ω → ℝ} (h : X.Covered cap v)
    (hw : ∀ j, 0 ≤ w j)
    (hv : ∀ t ω, ∑ p, ∑ j, v t j p ω * X.e t j p ω ≤ ∑ p, X.u t p ω * ∑ j, X.e t j p ω +
      ∑ j, (X.B j t).indicator (fun ω => w j * ∑ p, X.u t p ω * X.e t j p ω) ω) (r : J → ℝ) (hr0 : ∀ j, 0 ≤ r j)
    (hr : ∀ j, max (cap j - X.ib j) 0 ≤ r j * X.ib j) (hwr : ∀ j, w j ≤ r j) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ + X.δ' + ∑ j, X.δ j * min 1 (X.L₀ * r j) := by
  have hL := allowance_nonneg X
  refine ever_le X.info X.info_le X.S X.D X.S_meas X.D_meas X.B X.B_info X.charge (X.excess cap w)
    (charge_measurable X) (excess_measurable X cap w) (charge_nonneg X) (excess_nonneg X cap hw)
    (covered_le X h hv) X.L₀ X.δ' X.spend X.other_le _
    (fun j => mul_nonneg (false_nonneg X j) (le_min zero_le_one (mul_nonneg hL (hr0 j)))) fun j => ?_
  rcases le_total 1 (X.L₀ * r j) with h1 | h1
  · left
    rw [min_eq_left h1, mul_one, ← ofReal_measureReal (μ := μ) (s := ⋃ t, X.B j t)]
    exact ENNReal.ofReal_le_ofReal (X.false_le j)
  · right
    rw [min_eq_right h1]
    refine excess_le_chance (X.B j) (X.excess cap w j) (excess_measurable X cap w j)
      (excess_nonneg X cap hw j) _ _ (mul_nonneg hL (hr0 j)) (fun ω T => ?_) (X.false_le j)
    rw [mul_comm]
    exact excess_total X (hr0 j) (hr j) (hwr j) ω T

/-- (helper) Own hazards certified apart from the checks add nothing where the checks' certificates are false. -/
theorem own_apart (t : ℕ) (ω : Ω) : ∑ p, ∑ j, X.u t p ω * X.e t j p ω ≤ ∑ p, X.u t p ω * ∑ j, X.e t j p ω +
    ∑ j, (X.B j t).indicator (fun ω => (0 : ℝ) * ∑ p, X.u t p ω * X.e t j p ω) ω := by
  simp [mul_sum]

/-- (helper) `(1 − ῑ)/ῑ` in the form the helpers use. -/
theorem ratio_eq (j : J) : max (1 - X.ib j) 0 ≤ (1 - X.ib j) / X.ib j * X.ib j ∧ 0 ≤ (1 - X.ib j) / X.ib j := by
  have h := X.ib_pos j
  have h1 := X.ib_le_one j
  exact ⟨by rw [div_mul_cancel₀ _ h.ne', max_eq_left (by linarith)], div_nonneg (by linarith) h.le⟩

/-- **A certificate of the checks that fails, one term for each class (Section S5.13(1)).** Let units escape with
chance at most the level charged for their class, never below `ῑ_j ∈ (0, 1]`, where the class's certificates hold, and
with any chance where they are false; let the parties' own hazards be certified apart from the checks; let the charges
stay within `L₀` on every path. Let the certificates of class `j` ever be false with chance at most `δ_j`, whatever
the dependence, and some other premise ever fail with chance at most `δ'`. Then the chance of a severe harm through
the bottleneck, ever, is at most `L₀ + δ' + ∑ δ_j min(1, L₀ (1 − ῑ_j)/ῑ_j)`. -/
theorem false_certificates [IsProbabilityMeasure μ] (h : X.Covered (fun _ => 1) fun t _ p => X.u t p) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ + X.δ' + ∑ j, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) := by
  exact ever_le_classes X h (w := fun _ => 0) (fun _ => le_rfl) (own_apart X) _ (fun j => (ratio_eq X j).2)
    (fun j => (ratio_eq X j).1) fun j => (ratio_eq X j).2

/-- **A certificate that several classes share (Section S5.13(1)).** Let the certificates be `c : C`, each ever false
with chance at most `d c`, and let class `j` rest on those in `rests j`: its certificates are false only where one of
them is. Then a certificate that several classes share counts in each of them: class `j` has `δ_j = ∑ d_c` over `rests
j`. -/
theorem shared_certificates [IsProbabilityMeasure μ] {C : Type*} (rests : J → Finset C) (false' : C → ℕ → Set Ω)
    (d : C → ℝ) (hd : ∀ c, μ.real (⋃ t, false' c t) ≤ d c) (hB : ∀ j t, X.B j t ⊆ ⋃ c ∈ rests j, false' c t)
    (h : X.Covered (fun _ => 1) fun t _ p => X.u t p) :
    μ.real (⋃ t, X.S t) ≤
      X.L₀ + X.δ' + ∑ j, (∑ c ∈ rests j, d c) * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) := by
  have h1 : ∀ j, μ.real (⋃ t, X.B j t) ≤ ∑ c ∈ rests j, d c := fun j => by
    have h2 : (⋃ t, X.B j t) ⊆ ⋃ c ∈ rests j, ⋃ t, false' c t := by
      intro ω hω
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hω
      obtain ⟨c, hc, h3⟩ := Set.mem_iUnion₂.mp (hB j t ht)
      exact Set.mem_iUnion₂.mpr ⟨c, hc, Set.mem_iUnion.mpr ⟨t, h3⟩⟩
    exact (measureReal_mono h2 (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun c _ => hd c))
  exact false_certificates { X with δ := fun j => ∑ c ∈ rests j, d c, false_le := h1 } h

open Classical in
/-- **A shared certificate need count only once (sharper than Section S5.13(1)).** Let each certificate `c : C`, ever
false with chance at most `d c`, have a level `b c` in `(0, 1]` that is at most the `ῑ_j` of every class that rests on
it. Then it is enough to count it once, at `b c`: the chance of a severe harm through the bottleneck, ever, is at most
`L₀ + δ' + ∑_c d_c min(1, L₀ (1 − b_c)/b_c)`. Given, besides, that which certificates are false is part of `info t`.
-/
theorem shared_certificate_once [IsProbabilityMeasure μ] {C : Type*} [Fintype C] (rests : J → Finset C)
    (false' : C → ℕ → Set Ω) (d b : C → ℝ) (hd : ∀ c, μ.real (⋃ t, false' c t) ≤ d c)
    (hinf : ∀ c t, MeasurableSet[X.info t] (false' c t)) (hB : ∀ j t, X.B j t ⊆ ⋃ c ∈ rests j, false' c t)
    (hb0 : ∀ c, 0 < b c) (hb1 : ∀ c, b c ≤ 1) (hb : ∀ j, ∀ c ∈ rests j, b c ≤ X.ib j)
    (h : X.Covered (fun _ => 1) fun t _ p => X.u t p) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ + X.δ' + ∑ c, d c * min 1 (X.L₀ * ((1 - b c) / b c)) := by
  have hL := allowance_nonneg X
  have hr0 : ∀ c, 0 ≤ (1 - b c) / b c := fun c => div_nonneg (by linarith [hb1 c]) (hb0 c).le
  have hd0 : ∀ c, 0 ≤ d c := fun c => measureReal_nonneg.trans (hd c)
  have hxm : ∀ c t, Measurable fun ω => (1 - b c) / b c * X.charge t ω := fun c t =>
    (charge_measurable X t).const_mul _
  have hx0 : ∀ c t ω, 0 ≤ (1 - b c) / b c * X.charge t ω := fun c t ω => mul_nonneg (hr0 c) (charge_nonneg X t ω)
  refine ever_le X.info X.info_le X.S X.D X.S_meas X.D_meas false' hinf X.charge
    (fun c t ω => (1 - b c) / b c * X.charge t ω) (charge_measurable X) hxm (charge_nonneg X) hx0 (fun t => ?_)
    X.L₀ X.δ' X.spend X.other_le _ (fun c => mul_nonneg (hd0 c) (le_min zero_le_one (mul_nonneg hL (hr0 c))))
    fun c => ?_
  · obtain ⟨A, esc, hA, h1, h2, h3⟩ := h t
    filter_upwards [h3] with ω h3
    refine h3.trans ?_
    set R : ℝ := ∑ c, if ω ∈ false' c t then (1 - b c) / b c else 0 with hR
    have hR1 : ∀ c, ω ∈ false' c t → (1 - b c) / b c ≤ R := fun c hc => by
      have h4 := single_le_sum (f := fun c => if ω ∈ false' c t then (1 - b c) / b c else 0) (s := univ)
        (fun c _ => by split_ifs; exacts [hr0 c, le_rfl]) (mem_univ c)
      simpa only [hc, ite_true] using h4
    have hR0 : 0 ≤ R := sum_nonneg fun c _ => by split_ifs; exacts [hr0 c, le_rfl]
    have h4 : ∀ j p, esc j p ω * X.e t j p ω ≤ (1 + R) * (X.lev t j p ω * X.e t j p ω) := fun j p => by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (X.e_nonneg t j p ω)
      have hl := X.lev_ge t j p ω
      have hl0 := (X.ib_pos j).le.trans hl
      by_cases hω : ω ∈ X.B j t
      · obtain ⟨c, hc, hcf⟩ := Set.mem_iUnion₂.mp (hB j t hω)
        have h5 : (1 + (1 - b c) / b c) * b c = 1 := by have := (hb0 c).ne'; field_simp; ring
        calc esc j p ω ≤ 1 := h2 j p ω hω
          _ = (1 + (1 - b c) / b c) * b c := h5.symm
          _ ≤ (1 + R) * X.lev t j p ω := mul_le_mul (by linarith [hR1 c hcf]) ((hb j c hc).trans hl) (hb0 c).le
              (by linarith)
      · exact (h1 j p ω hω).trans (le_mul_of_one_le_left hl0 (by linarith))
    have h5 : ∑ p ∈ A ω, ∑ j, esc j p ω * X.e t j p ω ≤
        (1 + R) * topSum X.m fun p => ∑ j, X.lev t j p ω * X.e t j p ω := by
      calc ∑ p ∈ A ω, ∑ j, esc j p ω * X.e t j p ω ≤
            ∑ p ∈ A ω, (1 + R) * ∑ j, X.lev t j p ω * X.e t j p ω := by
            refine sum_le_sum fun p _ => ?_
            rw [mul_sum]
            exact sum_le_sum fun j _ => h4 j p
        _ ≤ _ := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (coalition_le_topSum X.m_le (leveled_nonneg X t ω) (hA ω)) (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 X.γ_nonneg
    have h7 : ∑ p, ∑ j, X.u t p ω * X.e t j p ω ≤ (1 + R) * ∑ p, X.u t p ω * ∑ j, X.e t j p ω := by
      simp only [← mul_sum]
      exact le_mul_of_one_le_left (own_nonneg X t ω) (by linarith)
    have h8 : ∑ c, (false' c t).indicator (fun ω => (1 - b c) / b c * X.charge t ω) ω = R * X.charge t ω := by
      rw [hR, sum_mul]
      refine sum_congr rfl fun c _ => ?_
      by_cases hc : ω ∈ false' c t <;> simp [hc]
    rw [h8]
    unfold ClassLedger.charge
    linarith
  · rcases le_total 1 (X.L₀ * ((1 - b c) / b c)) with h1 | h1
    · left
      rw [min_eq_left h1, mul_one, ← ofReal_measureReal (μ := μ) (s := ⋃ t, false' c t)]
      exact ENNReal.ofReal_le_ofReal (hd c)
    · right
      rw [min_eq_right h1]
      refine excess_le_chance (false' c) _ (hxm c) (hx0 c) _ _ (mul_nonneg hL (hr0 c)) (fun ω T => ?_) (hd c)
      rw [← mul_sum, mul_comm X.L₀]
      exact mul_le_mul_of_nonneg_left (X.spend ω T) (hr0 c)

/-- **Counting a shared certificate once gives the lower bound (beside Section S5.13(1)).** With `b c` the least `ῑ_j`
of the classes that rest on `c`, the sum of `shared_certificate_once` is at most that of `shared_certificates`. -/
theorem once_le_each [IsProbabilityMeasure μ] {C : Type*} [Fintype C] [DecidableEq C] (rests : J → Finset C)
    (d b : C → ℝ) (hd : ∀ c, 0 ≤ d c) (hb : ∀ c, ∃ j, c ∈ rests j ∧ X.ib j = b c) :
    ∑ c, d c * min 1 (X.L₀ * ((1 - b c) / b c)) ≤
      ∑ j, (∑ c ∈ rests j, d c) * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) := by
  have hL := allowance_nonneg X
  have h0 : ∀ j, 0 ≤ min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) := fun j =>
    le_min zero_le_one (mul_nonneg hL (ratio_eq X j).2)
  have h1 : ∀ j, (∑ c ∈ rests j, d c) * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) =
      ∑ c, if c ∈ rests j then d c * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) else 0 := fun j => by
    rw [sum_mul, sum_ite_mem, univ_inter]
  rw [sum_congr rfl fun j _ => h1 j, sum_comm]
  refine sum_le_sum fun c _ => ?_
  obtain ⟨j, hj, hbj⟩ := hb c
  have h2 := single_le_sum (s := univ)
    (f := fun j => if c ∈ rests j then d c * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) else 0)
    (fun j _ => by split_ifs; exacts [mul_nonneg (hd c) (h0 j), le_rfl]) (mem_univ j)
  simpa only [hj, ite_true, hbj] using h2

/-- **Own hazards that rise with a false certificate, up to a point (beside Section S5.13(1)).** The bound still holds
when the own hazards in a class rise where its certificates are false, as long as they rise to at most `1/ῑ_j` times
what is charged: so when what the checks remove of them is no more than what they remove of an escape. Past that the
bound can fail (`Veil.ShortBoundsControls.own_hazards_need_apart`). -/
theorem own_rise_covered [IsProbabilityMeasure μ] {v : ℕ → J → ι → Ω → ℝ} (h : X.Covered (fun _ => 1) v)
    (hhold : ∀ t j p ω, ω ∉ X.B j t → v t j p ω ≤ X.u t p ω)
    (hfalse : ∀ t j p ω, ω ∈ X.B j t → v t j p ω ≤ X.u t p ω / X.ib j) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ + X.δ' + ∑ j, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) := by
  refine ever_le_classes X h (w := fun j => (1 - X.ib j) / X.ib j) (fun j => (ratio_eq X j).2) (fun t ω => ?_) _
    (fun j => (ratio_eq X j).2) (fun j => (ratio_eq X j).1) fun j => le_rfl
  have h1 : ∀ j, ∑ p, v t j p ω * X.e t j p ω ≤ ∑ p, X.u t p ω * X.e t j p ω +
      (X.B j t).indicator (fun ω => (1 - X.ib j) / X.ib j * ∑ p, X.u t p ω * X.e t j p ω) ω := fun j => by
    by_cases hω : ω ∈ X.B j t
    · rw [Set.indicator_of_mem hω, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun p _ => ?_
      refine (mul_le_mul_of_nonneg_right (hfalse t j p ω hω) (X.e_nonneg t j p ω)).trans (le_of_eq ?_)
      have := (X.ib_pos j).ne'
      field_simp
      ring
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hhold t j p ω hω) (X.e_nonneg t j p ω)
  simp only [mul_sum]
  rw [sum_comm, sum_comm (f := fun p j => X.u t p ω * X.e t j p ω), ← sum_add_distrib]
  simpa only [mul_sum] using sum_le_sum fun j (_ : j ∈ univ) => h1 j

/-- (helper) Every certificate false in every round, with own hazards at most `1/min_j ῑ_j` times what is charged. -/
theorem every_false_aux [IsProbabilityMeasure μ] [Nonempty J] {v : ℕ → J → ι → Ω → ℝ} (h : X.Covered (fun _ => 1) v)
    (hv : ∀ t j p ω, v t j p ω ≤ X.u t p ω / univ.inf' univ_nonempty X.ib) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ / univ.inf' univ_nonempty X.ib + X.δ' := by
  classical
  set b := univ.inf' univ_nonempty X.ib with hb
  have hb0 : 0 < b := (Finset.lt_inf'_iff _).mpr fun j _ => X.ib_pos j
  have hbj : ∀ j, b ≤ X.ib j := fun j => Finset.inf'_le _ (mem_univ j)
  have hb1 : b ≤ 1 := (hbj (Classical.arbitrary J)).trans (X.ib_le_one _)
  have h1 := ever_le X.info X.info_le X.S X.D X.S_meas X.D_meas X.B X.B_info (fun t ω => X.charge t ω / b)
    (fun _ _ _ => 0) (fun t => (charge_measurable X t).div_const b) (fun _ _ => measurable_const)
    (fun t ω => div_nonneg (charge_nonneg X t ω) hb0.le) (fun _ _ _ => le_rfl) (fun t => ?_) (X.L₀ / b) X.δ'
    (fun ω T => ?_) X.other_le (fun _ => 0) (fun _ => le_rfl) fun j => Or.inr (by simp)
  · simpa using h1
  · obtain ⟨A, esc, hA, h1, h2, h3⟩ := h t
    filter_upwards [h3] with ω h3
    refine h3.trans ?_
    have h4 : ∀ j p, esc j p ω * X.e t j p ω ≤ X.lev t j p ω * X.e t j p ω / b := fun j p => by
      rw [mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ?_ (X.e_nonneg t j p ω)
      rw [le_div_iff₀ hb0]
      have hl := X.lev_ge t j p ω
      have hl0 := (X.ib_pos j).le.trans hl
      by_cases hω : ω ∈ X.B j t
      · have h5 := mul_le_mul_of_nonneg_right (h2 j p ω hω) hb0.le
        linarith [hbj j]
      · have h5 := mul_le_mul_of_nonneg_right (h1 j p ω hω) hb0.le
        have h6 := mul_le_mul_of_nonneg_left hb1 hl0
        linarith
    have h5 : ∑ p ∈ A ω, ∑ j, esc j p ω * X.e t j p ω ≤
        topSum X.m (fun p => ∑ j, X.lev t j p ω * X.e t j p ω) / b := by
      calc ∑ p ∈ A ω, ∑ j, esc j p ω * X.e t j p ω ≤ ∑ p ∈ A ω, (∑ j, X.lev t j p ω * X.e t j p ω) / b := by
            refine sum_le_sum fun p _ => ?_
            rw [sum_div]
            exact sum_le_sum fun j _ => h4 j p
        _ = (∑ p ∈ A ω, ∑ j, X.lev t j p ω * X.e t j p ω) / b := (sum_div _ _ _).symm
        _ ≤ _ := div_le_div_of_nonneg_right (coalition_le_topSum X.m_le (leveled_nonneg X t ω) (hA ω)) hb0.le
    have h6 := mul_le_mul_of_nonneg_left h5 X.γ_nonneg
    have h8 : ∑ p, ∑ j, v t j p ω * X.e t j p ω ≤ (∑ p, X.u t p ω * ∑ j, X.e t j p ω) / b := by
      rw [sum_div]
      refine sum_le_sum fun p _ => ?_
      rw [mul_div_right_comm, mul_sum]
      exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hv t j p ω) (X.e_nonneg t j p ω)
    have h9 : ∑ j, (X.B j t).indicator (fun _ => (0 : ℝ)) ω = 0 := sum_eq_zero fun j _ => by simp
    rw [h9, add_zero]
    unfold ClassLedger.charge
    rw [add_div]
    rw [← mul_div_assoc] at h6
    exact add_le_add h6 h8
  · rw [← sum_div]
    exact div_le_div_of_nonneg_right (X.spend ω T) hb0.le

/-- (helper) The least of the least levels lies in `(0, 1]`. -/
theorem least_level [Nonempty J] : 0 < univ.inf' univ_nonempty X.ib ∧ univ.inf' univ_nonempty X.ib ≤ 1 := by
  exact ⟨(Finset.lt_inf'_iff _).mpr fun j _ => X.ib_pos j,
    (Finset.inf'_le _ (mem_univ (Classical.arbitrary J))).trans (X.ib_le_one _)⟩

/-- **Every certificate of the checks false in every round (Section S5.13(1)).** Whichever certificates of the checks
are false, and in whichever rounds, every one in every round included, the chance of a severe harm through the
bottleneck, ever, is at most `L₀ / min_j ῑ_j + δ'`. -/
theorem every_certificate_false [IsProbabilityMeasure μ] [Nonempty J]
    (h : X.Covered (fun _ => 1) fun t _ p => X.u t p) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ / univ.inf' univ_nonempty X.ib + X.δ' := by
  exact every_false_aux X h fun t _ p ω => le_div_self (X.u_nonneg t p ω) (least_level X).1 (least_level X).2

/-- **The same with own hazards that rise (beside Section S5.13(1)).** The bound of `every_certificate_false` still
holds when the own hazards rise with the false certificates to at most `1/min_j ῑ_j` times what is charged. -/
theorem every_certificate_false_own_rise [IsProbabilityMeasure μ] [Nonempty J] {v : ℕ → J → ι → Ω → ℝ}
    (h : X.Covered (fun _ => 1) v) (hv : ∀ t j p ω, v t j p ω ≤ X.u t p ω / univ.inf' univ_nonempty X.ib) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ / univ.inf' univ_nonempty X.ib + X.δ' := by
  exact every_false_aux X h hv

/-- (helper) Rounds in which a false certificate has not been found are at most `1/w` in mean, on the event that it is
ever false: each such round finds it with chance at least `w` given the past. -/
theorem unfound_rounds [IsProbabilityMeasure μ] (info : ℕ → MeasurableSpace Ω) (hinfo : ∀ t, info t ≤ mΩ)
    (B Found : ℕ → Set Ω) (hB : ∀ t, MeasurableSet[info t] (B t)) (hF : ∀ t, MeasurableSet (Found t))
    (hFi : ∀ s t, s < t → MeasurableSet[info t] (Found s)) (w : ℝ) (hw : 0 < w)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B t → (∀ s < t, ω ∉ Found s) → w ≤ (μ⟦Found t|info t⟧) ω) :
    ENNReal.ofReal w * ∑' t, μ (B t ∩ ⋂ s ∈ Set.Iio t, (Found s)ᶜ) ≤ μ (⋃ t, B t) := by
  set U : ℕ → Set Ω := fun t => B t ∩ ⋂ s ∈ Set.Iio t, (Found s)ᶜ with hU
  have hUi : ∀ t, MeasurableSet[info t] (U t) := fun t =>
    (hB t).inter (MeasurableSet.biInter (Set.to_countable _) fun s hs => (hFi s t hs).compl)
  have hUm : ∀ t, MeasurableSet (U t) := fun t => hinfo t _ (hUi t)
  have h1 : ∀ t, ENNReal.ofReal w * μ (U t) ≤ μ (Found t ∩ U t) := fun t => by
    have h2 : ∫ _ω in U t, w ∂μ ≤ ∫ ω in U t, (μ⟦Found t|info t⟧) ω ∂μ := by
      refine setIntegral_mono_on_ae (integrable_const w).integrableOn integrable_condExp.integrableOn (hUm t) ?_
      filter_upwards [hfound t] with ω h hω
      exact h hω.1 fun s hs => Set.mem_iInter₂.mp hω.2 s hs
    rw [ReleaseCharge.setIntegral_cond (hinfo t) _ _ (hF t) (hUi t), setIntegral_const, smul_eq_mul, mul_comm] at h2
    rw [← ofReal_measureReal (μ := μ) (s := U t), ← ofReal_measureReal (μ := μ) (s := Found t ∩ U t),
      ← ENNReal.ofReal_mul hw.le]
    exact ENNReal.ofReal_le_ofReal h2
  have hdis : Pairwise (Function.onFun Disjoint fun t => Found t ∩ U t) := by
    have key : ∀ a b, a < b → Disjoint (Found a ∩ U a) (Found b ∩ U b) := fun a b hab =>
      Set.disjoint_left.mpr fun ω ha hb => Set.mem_iInter₂.mp hb.2.2 a hab ha.1
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact key a b h
    · exact (key b a h).symm
  rw [← ENNReal.tsum_mul_left]
  refine (tsum_le_tsum h1).trans ?_
  rw [← measure_iUnion hdis fun t => (hF t).inter (hUm t)]
  exact measure_mono (Set.iUnion_mono fun t => fun ω hω => hω.2.1)

open Classical in
/-- (helper) At most `l` rounds come after the first finding and no more than `l` after any. -/
theorem rounds_after (P : ℕ → Prop) (l T : ℕ) :
    ((range T).filter fun t => (∃ s < t, P s) ∧ ∀ s, P s → t ≤ s + l).card ≤ l := by
  by_cases h : ∃ s, P s
  · have h1 : ((range T).filter fun t => (∃ s < t, P s) ∧ ∀ s, P s → t ≤ s + l) ⊆
        Ioc (Nat.find h) (Nat.find h + l) := fun t ht => by
      obtain ⟨_, ⟨s, hs, hP⟩, h2⟩ := mem_filter.mp ht
      exact mem_Ioc.mpr ⟨(Nat.find_min' h hP).trans_lt hs, h2 _ (Nat.find_spec h)⟩
    exact (card_le_card h1).trans (by simp)
  · rw [filter_eq_empty_iff.mpr]
    · simp
    · rintro t _ ⟨⟨s, _, hP⟩, _⟩
      exact h ⟨s, hP⟩

/-- (helper) A class whose false certificates are found and that closes at most `l` rounds later adds at most `c` a
round for `1/w + l` rounds in mean. -/
theorem found_excess [IsProbabilityMeasure μ] (info : ℕ → MeasurableSpace Ω) (hinfo : ∀ t, info t ≤ mΩ)
    (B Found : ℕ → Set Ω) (hB : ∀ t, MeasurableSet[info t] (B t)) (hF : ∀ t, MeasurableSet (Found t))
    (hFi : ∀ s t, s < t → MeasurableSet[info t] (Found s)) (w : ℝ) (hw : 0 < w)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, ω ∈ B t → (∀ s < t, ω ∉ Found s) → w ≤ (μ⟦Found t|info t⟧) ω)
    (x : ℕ → Ω → ℝ) (l : ℕ) (c δ : ℝ) (hc : 0 ≤ c) (hx : ∀ t ω, x t ω ≤ c)
    (hclose : ∀ s t ω, ω ∈ Found s → s + l < t → x t ω = 0) (hδ : μ.real (⋃ t, B t) ≤ δ) :
    ∑' t, ∫⁻ ω in B t, ENNReal.ofReal (x t ω) ∂μ ≤ ENNReal.ofReal (δ * (c * (1 / w + l))) := by
  classical
  have hδ0 : 0 ≤ δ := measureReal_nonneg.trans hδ
  have hBm : ∀ t, MeasurableSet (B t) := fun t => hinfo t _ (hB t)
  set U : ℕ → Set Ω := fun t => B t ∩ ⋂ s ∈ Set.Iio t, (Found s)ᶜ with hU
  set A : ℕ → Set Ω := fun t => {ω | (∃ s < t, ω ∈ Found s) ∧ ∀ s, ω ∈ Found s → t ≤ s + l} with hA
  have hAm : ∀ t, MeasurableSet (A t) := fun t => by
    have h1 : A t = (⋃ s ∈ Set.Iio t, Found s) ∩ ⋂ s, if t ≤ s + l then Set.univ else (Found s)ᶜ := by
      ext ω
      simp only [hA, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Iio, exists_prop, Set.mem_iInter]
      refine and_congr_right fun _ => forall_congr' fun s => ?_
      by_cases h : t ≤ s + l <;> simp [h]
    rw [h1]
    refine (MeasurableSet.biUnion (Set.to_countable _) fun s _ => hF s).inter (MeasurableSet.iInter fun s => ?_)
    split_ifs
    · exact MeasurableSet.univ
    · exact (hF s).compl
  set E := ⋃ t, B t with hE
  have hEm : MeasurableSet E := MeasurableSet.iUnion hBm
  have hUm : ∀ t, MeasurableSet (U t) := fun t => (hBm t).inter
    (MeasurableSet.biInter (Set.to_countable _) fun s _ => (hF s).compl)
  -- one round: the class is open and false only before the finding, or within `l` rounds of the first
  have h1 : ∀ t, ∫⁻ ω in B t, ENNReal.ofReal (x t ω) ∂μ ≤ ENNReal.ofReal c * (μ (U t) + μ (A t ∩ E)) := fun t => by
    rw [← lintegral_indicator (hBm t)]
    calc ∫⁻ ω, (B t).indicator (fun ω => ENNReal.ofReal (x t ω)) ω ∂μ ≤
          ∫⁻ ω, (U t ∪ A t ∩ E).indicator (fun _ => ENNReal.ofReal c) ω ∂μ := by
          refine lintegral_mono fun ω => ?_
          by_cases h2 : ω ∈ U t ∪ A t ∩ E
          · rw [Set.indicator_of_mem h2]
            by_cases h3 : ω ∈ B t
            · rw [Set.indicator_of_mem h3]; exact ENNReal.ofReal_le_ofReal (hx t ω)
            · rw [Set.indicator_of_notMem h3]; exact zero_le
          · rw [Set.indicator_of_notMem h2]
            by_cases h3 : ω ∈ B t
            · have h4 : ∃ s < t, ω ∈ Found s := by
                by_contra h4
                push Not at h4
                exact h2 (Or.inl ⟨h3, Set.mem_iInter₂.mpr fun s hs => h4 s hs⟩)
              have h5 : ¬∀ s, ω ∈ Found s → t ≤ s + l := fun h5 =>
                h2 (Or.inr ⟨⟨h4, h5⟩, Set.mem_iUnion.mpr ⟨t, h3⟩⟩)
              push Not at h5
              obtain ⟨s, h6, h7⟩ := h5
              rw [Set.indicator_of_mem h3, hclose s t ω h6 h7, ENNReal.ofReal_zero]
            · rw [Set.indicator_of_notMem h3]
      _ = ENNReal.ofReal c * μ (U t ∪ A t ∩ E) := lintegral_indicator_const ((hUm t).union ((hAm t).inter hEm)) _
      _ ≤ _ := mul_le_mul_right (measure_union_le _ _) _
  have h2 : ∑' t, μ (U t) ≤ ENNReal.ofReal (δ / w) := by
    have h3 := unfound_rounds (μ := μ) info hinfo B Found hB hF hFi w hw hfound
    have h4 : μ E ≤ ENNReal.ofReal δ := by
      rw [← ofReal_measureReal (μ := μ) (s := E)]; exact ENNReal.ofReal_le_ofReal hδ
    rw [ENNReal.ofReal_div_of_pos hw, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hw))
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h3.trans h4
  have h3 : ∑' t, μ (A t ∩ E) ≤ ENNReal.ofReal (l * δ) := by
    calc ∑' t, μ (A t ∩ E) = ∑' t, ∫⁻ ω in E, (A t).indicator 1 ω ∂μ := by
          refine tsum_congr fun t => ?_
          rw [lintegral_indicator_one (hAm t), Measure.restrict_apply (hAm t)]
      _ = ∫⁻ ω in E, ∑' t, (A t).indicator 1 ω ∂μ :=
          (lintegral_tsum fun t => (measurable_one.indicator (hAm t)).aemeasurable).symm
      _ ≤ ∫⁻ _ω in E, (l : ℝ≥0∞) ∂μ := by
          refine lintegral_mono fun ω => ENNReal.tsum_le_of_sum_range_le fun T => ?_
          have h4 : ∑ t ∈ range T, (A t).indicator (1 : Ω → ℝ≥0∞) ω =
              (((range T).filter fun t => (∃ s < t, ω ∈ Found s) ∧ ∀ s, ω ∈ Found s → t ≤ s + l).card : ℝ≥0∞) := by
            rw [card_filter, Nat.cast_sum]
            refine sum_congr rfl fun t _ => ?_
            rw [Set.indicator_apply]
            simp only [hA, Set.mem_ofPred_eq, Pi.one_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          rw [h4]
          exact_mod_cast rounds_after (fun s => ω ∈ Found s) l T
      _ = l * μ E := setLIntegral_const _ _
      _ ≤ l * ENNReal.ofReal δ := by
          refine mul_le_mul_right ?_ _
          rw [← ofReal_measureReal (μ := μ) (s := E)]; exact ENNReal.ofReal_le_ofReal hδ
      _ = ENNReal.ofReal (l * δ) := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg l), ENNReal.ofReal_natCast]
  refine (tsum_le_tsum h1).trans ?_
  rw [ENNReal.tsum_mul_left, tsum_add]
  refine (mul_le_mul_right (add_le_add h2 h3) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (div_nonneg hδ0 hw.le) (mul_nonneg (Nat.cast_nonneg l) hδ0), ← ENNReal.ofReal_mul hc]
  congr 1
  field_simp

/-- **A false certificate that is found, and its class closed (Section S5.13(1)).** In the setting of
`false_certificates`, take a set `F` of classes. For `j` in `F`, let a false certificate of the class be found in each
round with chance at least `w_j > 0` given every past at which it is false and not yet found, let the class hold no
exposure from more than `l_j` rounds after a finding on, and let `Top_m(e^j)` be at most `T̄_j` in every round. Such a
class adds at most `δ_j γ (1 − ῑ_j) T̄_j (1/w_j + l_j)`; every other class adds its term of `false_certificates`. -/
theorem found_and_closed [IsProbabilityMeasure μ] [DecidableEq J] (h : X.Covered (fun _ => 1) fun t _ p => X.u t p)
    (F : Finset J) (Found : J → ℕ → Set Ω) (hFi : ∀ j ∈ F, ∀ s t, s < t → MeasurableSet[X.info t] (Found j s))
    (w Tbar : J → ℝ) (l : J → ℕ) (hw : ∀ j ∈ F, 0 < w j)
    (hfound : ∀ j ∈ F, ∀ t, ∀ᵐ ω ∂μ, ω ∈ X.B j t → (∀ s < t, ω ∉ Found j s) → w j ≤ (μ⟦Found j t|X.info t⟧) ω)
    (hclose : ∀ j ∈ F, ∀ s t ω, ω ∈ Found j s → s + l j < t → ∀ p, X.e t j p ω = 0)
    (hT : ∀ j ∈ F, ∀ t ω, topSum X.m (fun p => X.e t j p ω) ≤ Tbar j) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ + X.δ' +
      ∑ j ∈ F, X.δ j * (X.γ * (1 - X.ib j) * Tbar j * (1 / w j + l j)) +
        ∑ j ∈ Fᶜ, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) := by
  have hL := allowance_nonneg X
  obtain ⟨ω₀⟩ := μ.nonempty_of_neZero
  have hT0 : ∀ j ∈ F, 0 ≤ Tbar j := fun j hj =>
    (topSum_nonneg X.m_le fun p => X.e_nonneg 0 j p ω₀).trans (hT j hj 0 ω₀)
  have hc0 : ∀ j ∈ F, 0 ≤ X.γ * (1 - X.ib j) * Tbar j := fun j hj =>
    mul_nonneg (mul_nonneg X.γ_nonneg (by linarith [X.ib_le_one j])) (hT0 j hj)
  have h1 := ever_le X.info X.info_le X.S X.D X.S_meas X.D_meas X.B X.B_info X.charge
    (X.excess (fun _ => 1) fun _ => 0) (charge_measurable X) (excess_measurable X _ _) (charge_nonneg X)
    (excess_nonneg X _ fun _ => le_rfl) (covered_le X h (own_apart X)) X.L₀ X.δ' X.spend X.other_le
    (fun j => if j ∈ F then X.δ j * (X.γ * (1 - X.ib j) * Tbar j * (1 / w j + l j)) else
      X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j))) (fun j => ?_) fun j => ?_
  · refine h1.trans (le_of_eq ?_)
    rw [← sum_add_sum_compl F, ← add_assoc]
    congr 1
    · congr 1
      exact sum_congr rfl fun j hj => by simp only [hj, ite_true]
    · exact sum_congr rfl fun j hj => by simp only [mem_compl.mp hj, ite_false]
  · by_cases hj : j ∈ F
    · simp only [hj, ite_true]
      have := hw j hj
      exact mul_nonneg (false_nonneg X j) (mul_nonneg (hc0 j hj) (by positivity))
    · simp only [hj, ite_false]
      exact mul_nonneg (false_nonneg X j) (le_min zero_le_one (mul_nonneg hL (ratio_eq X j).2))
  · by_cases hj : j ∈ F
    · right
      simp only [hj, ite_true]
      have hxe : ∀ t ω, X.excess (fun _ => 1) (fun _ => 0) j t ω =
          X.γ * (1 - X.ib j) * topSum X.m fun p => X.e t j p ω := fun t ω => by
        unfold ClassLedger.excess
        rw [max_eq_left (by linarith [X.ib_le_one j])]; ring
      refine found_excess X.info X.info_le (X.B j) (Found j) (X.B_info j)
        (fun t => X.info_le (t + 1) _ (hFi j hj t (t + 1) (Nat.lt_succ_self t))) (hFi j hj) (w j) (hw j hj)
        (hfound j hj) _ (l j) _ _ (hc0 j hj) (fun t ω => ?_) (fun s t ω h2 h3 => ?_) (X.false_le j)
      · rw [hxe]
        exact mul_le_mul_of_nonneg_left (hT j hj t ω) (mul_nonneg X.γ_nonneg (by linarith [X.ib_le_one j]))
      · classical
        rw [hxe]
        have h4 : (fun p => X.e t j p ω) = fun p => (0 : ℝ) * X.e t j p ω := by
          funext p; rw [hclose j hj s t ω h2 h3 p, mul_zero]
        rw [h4, topSum_smul _ _ _ le_rfl]; ring
    · simp only [hj, ite_false]
      rcases le_total 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) with h2 | h2
      · left
        rw [min_eq_left h2, mul_one, ← ofReal_measureReal (μ := μ) (s := ⋃ t, X.B j t)]
        exact ENNReal.ofReal_le_ofReal (X.false_le j)
      · right
        rw [min_eq_right h2]
        refine excess_le_chance (X.B j) _ (excess_measurable X _ _ j)
          (excess_nonneg X _ (fun _ => le_rfl) j) _ _ (mul_nonneg hL (ratio_eq X j).2) (fun ω T => ?_) (X.false_le j)
        rw [mul_comm]
        exact excess_total X (ratio_eq X j).2 (ratio_eq X j).1 (ratio_eq X j).2 ω T

/-- (helper) The most of `(1 − x)^n (x − s)`, by the inequality of the means. -/
theorem count_peak_le (n : ℕ) {s x : ℝ} (hx1 : x ≤ 1) (hsx : s ≤ x) :
    (1 - x) ^ n * (x - s) ≤ (1 - s) ^ (n + 1) * (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1) := by
  have hy : 0 ≤ 1 - x := by linarith
  have hz : 0 ≤ x - s := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- `n + 1` numbers with a mean of `n (1 − s)/(n + 1)`: `1 − x`, `n` times, and `n (x − s)`
  have h2 := Real.geom_mean_le_arith_mean2_weighted (w₁ := n / (n + 1)) (w₂ := 1 / (n + 1)) (p₁ := 1 - x)
    (p₂ := n * (x - s)) (by positivity) (by positivity) hy (mul_nonneg hn0.le hz) (by field_simp)
  have h3 : (n : ℝ) / (n + 1) * (1 - x) + 1 / (n + 1) * (n * (x - s)) = n * (1 - s) / (n + 1) := by
    field_simp; ring
  rw [h3] at h2
  have h4 := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg hy _) (Real.rpow_nonneg (mul_nonneg hn0.le hz) _)) h2 (n + 1)
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hy,
    ← Real.rpow_mul (mul_nonneg hn0.le hz)] at h4
  have h5 : (n : ℝ) / (n + 1) * ((n + 1 : ℕ) : ℝ) = n := by push_cast; field_simp
  have h6 : 1 / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
  rw [h5, h6, Real.rpow_natCast, Real.rpow_one] at h4
  have h7 : (n : ℝ) * ((1 - x) ^ n * (x - s)) ≤ n * ((1 - s) ^ (n + 1) * (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1)) := by
    calc (n : ℝ) * ((1 - x) ^ n * (x - s)) = (1 - x) ^ n * (n * (x - s)) := by ring
      _ ≤ (n * (1 - s) / (n + 1)) ^ (n + 1) := h4
      _ = _ := by rw [div_pow, mul_pow, pow_succ (n : ℝ)]; ring
  exact le_of_mul_le_mul_left h7 hn0

/-- **The most that a wrong count can add (Section S5.13(1), "The same for one count").** Let `s < 1` be the certified
chance `s̄` that the checks miss together, `k = ρ²` at most `1`, and `ῑ = s + (1 − s) k > 0`. Over every true chance
`x` in `[0, 1]`, the chance `(1 − x)^n` of a clean count of `n` draws times `L₀ (x − s)(1 − k)/ῑ` is at most `L₀ (1 −
k)/ῑ · (1 − s)^(n+1) n^n/(n + 1)^(n+1)`; and `x = (1 + n s)/(n + 1)`, which lies between `s` and `1`, attains it. -/
theorem count_peak (n : ℕ) {L₀ s k ib : ℝ} (hL : 0 ≤ L₀) (hs1 : s < 1) (hk : k ≤ 1) (hib : 0 < ib) :
    (∀ x, 0 ≤ x → x ≤ 1 → (1 - x) ^ n * (L₀ * (max (x - s) 0 * (1 - k)) / ib) ≤
      L₀ * (1 - k) / ib * ((1 - s) ^ (n + 1) * (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1))) ∧
    s < (1 + n * s) / (n + 1) ∧ (1 + n * s) / (n + 1) ≤ 1 ∧
      (1 - (1 + n * s) / (n + 1)) ^ n * (L₀ * (max ((1 + n * s) / (n + 1) - s) 0 * (1 - k)) / ib) =
        L₀ * (1 - k) / ib * ((1 - s) ^ (n + 1) * (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc : 0 ≤ L₀ * (1 - k) / ib := div_nonneg (mul_nonneg hL (by linarith)) hib.le
  have h1 : (1 + n * s) / (n + 1) - s = (1 - s) / (n + 1) := by field_simp; ring
  have h2 : 1 - (1 + n * s) / (n + 1) = (1 - s) * n / (n + 1) := by field_simp; ring
  refine ⟨fun x hx0 hx1 => ?_, ?_, ?_, ?_⟩
  · have e : (1 - x) ^ n * (L₀ * (max (x - s) 0 * (1 - k)) / ib) =
        L₀ * (1 - k) / ib * ((1 - x) ^ n * max (x - s) 0) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rcases le_total s x with h | h
    · rw [max_eq_left (by linarith)]; exact count_peak_le n hx1 h
    · rw [max_eq_right (by linarith), mul_zero]
      exact div_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (by positivity)) (by positivity)
  · have : 0 < (1 - s) / (n + 1) := div_pos (by linarith) hn1
    linarith
  · have : 0 ≤ (1 - s) * n / (n + 1) := div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg n)) hn1.le
    linarith
  · rw [h2, max_eq_left (by rw [h1]; exact div_nonneg (by linarith) hn1.le), h1, div_pow, mul_pow, pow_succ (1 - s),
      pow_succ ((n : ℝ) + 1)]
    have := hn1.ne'
    field_simp

open Classical in
/-- **A class certified by one count of clean draws (Section S5.13(1), "The same for one count").** In the setting of
`false_certificates`, let the class `j₀` be charged at `ῑ = s̄ + (1 − s̄) ρ²` or more, and let its checks miss
together with one fixed chance `x`: a unit of it then escapes with chance at most `x + (1 − x) ρ²`. Let `n` draws,
each a miss with chance `x` and independent of one another, be taken before the class opens, and let it open (`Op t`:
it is open in round `t`) only if all are clean. Then what a wrong `s̄` adds is at most the chance `(1 − x)^n` of a
clean count times `L₀ (x − s̄)(1 − ρ²)/ῑ`, or nothing when `x ≤ s̄`; and that is at most `L₀ (1 − ρ²)/ῑ · (1 −
s̄)^(n+1) n^n/(n + 1)^(n+1)`, whatever `x` is. Every other class has its term as before. -/
theorem one_count [IsProbabilityMeasure μ] (j₀ : J) (Op : ℕ → Set Ω) (hOp : ∀ t, MeasurableSet[X.info t] (Op t))
    (hclosed : ∀ t p ω, ω ∉ Op t → X.e t j₀ p ω = 0) (n : ℕ) (M : Fin n → Set Ω) (hM : ∀ i, MeasurableSet (M i))
    (hind : iIndepSet M μ) (x s ρ : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hs1 : s < 1) (hρ : ρ ^ 2 ≤ 1)
    (hx : ∀ i, μ.real (M i) = x) (hclean : ∀ t, Op t ⊆ ⋂ i, (M i)ᶜ) (hib : X.ib j₀ = s + (1 - s) * ρ ^ 2)
    (h : ∀ t, ∃ (A : Ω → Finset ι) (esc : J → ι → Ω → ℝ), (∀ ω, (A ω).card ≤ X.m) ∧
      (∀ j, j ≠ j₀ → ∀ p ω, ω ∉ X.B j t → esc j p ω ≤ X.lev t j p ω) ∧
      (∀ j, j ≠ j₀ → ∀ p ω, ω ∈ X.B j t → esc j p ω ≤ 1) ∧ (∀ p ω, esc j₀ p ω ≤ x + (1 - x) * ρ ^ 2) ∧
        ∀ᵐ ω ∂μ, (μ⟦X.S t ∩ (X.D t)ᶜ|X.info t⟧) ω ≤
          X.γ * ∑ p ∈ A ω, ∑ j, esc j p ω * X.e t j p ω + ∑ p, ∑ j, X.u t p ω * X.e t j p ω) :
    μ.real (⋃ t, X.S t) ≤ X.L₀ + X.δ' + ∑ j ∈ univ.erase j₀, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) +
        (1 - x) ^ n * (X.L₀ * (max (x - s) 0 * (1 - ρ ^ 2)) / X.ib j₀) ∧
      (1 - x) ^ n * (X.L₀ * (max (x - s) 0 * (1 - ρ ^ 2)) / X.ib j₀) ≤
        X.L₀ * (1 - ρ ^ 2) / X.ib j₀ * ((1 - s) ^ (n + 1) * (n : ℝ) ^ n / ((n : ℝ) + 1) ^ (n + 1)) := by
  have hL := allowance_nonneg X
  have hb := X.ib_pos j₀
  refine ⟨?_, (count_peak n hL hs1 hρ hb).1 x hx0 hx1⟩
  -- the chance that the class ever opens
  have hopen : μ.real (⋃ t, Op t) ≤ (1 - x) ^ n := by
    refine (measureReal_mono (Set.iUnion_subset hclean) (measure_ne_top _ _)).trans (le_of_eq ?_)
    have h1 := (iIndepSet_iff_iIndep M μ).mp hind |>.meas_iInter (s := fun i => (M i)ᶜ)
      fun i => (MeasurableSpace.measurableSet_generateFrom rfl).compl
    rw [measureReal_def, h1, ENNReal.toReal_prod]
    have h2 : ∀ i, (μ (M i)ᶜ).toReal = 1 - x := fun i => by
      rw [← hx i, ← measureReal_def, probReal_compl_eq_one_sub (hM i)]
    simp [h2]
  -- the same ledger, with "false" in the class `j₀` read as "open"
  let X' : ClassLedger μ ι J :=
    { X with
      B := fun j t => if j = j₀ then Op t else X.B j t
      δ := fun j => if j = j₀ then (1 - x) ^ n else X.δ j
      B_info := fun j t => by
        show MeasurableSet[X.info t] (if j = j₀ then Op t else X.B j t)
        split_ifs
        · exact hOp t
        · exact X.B_info j t
      false_le := fun j => by
        show μ.real (⋃ t, if j = j₀ then Op t else X.B j t) ≤ if j = j₀ then (1 - x) ^ n else X.δ j
        by_cases hj : j = j₀
        · simp only [hj, ite_true]; exact hopen
        · simp only [hj, ite_false]; exact X.false_le j }
  have hcov : X'.Covered (fun j => if j = j₀ then x + (1 - x) * ρ ^ 2 else 1) fun t _ p => X.u t p := fun t => by
    obtain ⟨A, esc, h1, h2, h3, h4, h5⟩ := h t
    refine ⟨A, fun j p ω => if j = j₀ ∧ ω ∉ Op t then X.lev t j p ω else esc j p ω, h1, fun j p ω hω => ?_,
      fun j p ω hω => ?_, ?_⟩
    · by_cases hj : j = j₀
      · have h6 : ω ∉ Op t := by simpa [X', hj] using hω
        simp only [hj, h6, not_false_eq_true, and_self, ite_true]; exact le_rfl
      · have h6 : ω ∉ X.B j t := by simpa [X', hj] using hω
        simp only [hj, false_and, ite_false]; exact h2 j hj p ω h6
    · by_cases hj : j = j₀
      · have h6 : ω ∈ Op t := by simpa [X', hj] using hω
        subst hj
        simp only [h6, not_true_eq_false, and_false, ite_false, ite_true]; exact h4 p ω
      · have h6 : ω ∈ X.B j t := by simpa [X', hj] using hω
        simp only [hj, false_and, ite_false]; exact h3 j hj p ω h6
    · filter_upwards [h5] with ω h5
      refine h5.trans (le_of_eq ?_)
      show _ = X.γ * ∑ p ∈ A ω, ∑ j, (if j = j₀ ∧ ω ∉ Op t then X.lev t j p ω else esc j p ω) * X.e t j p ω +
        ∑ p, ∑ j, X.u t p ω * X.e t j p ω
      congr 2
      refine sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
      by_cases hj : j = j₀ ∧ ω ∉ Op t
      · obtain ⟨rfl, h6⟩ := hj
        rw [hclosed t p ω h6, mul_zero, mul_zero]
      · simp only [hj, ite_false]
  have hk : 0 ≤ 1 - ρ ^ 2 := by linarith
  have hd : x + (1 - x) * ρ ^ 2 - X.ib j₀ = (x - s) * (1 - ρ ^ 2) := by rw [hib]; ring
  have hm : max (x + (1 - x) * ρ ^ 2 - X.ib j₀) 0 = max (x - s) 0 * (1 - ρ ^ 2) := by
    rw [hd, max_mul_of_nonneg _ _ hk, zero_mul]
  have hq : 0 ≤ max (x - s) 0 * (1 - ρ ^ 2) / X.ib j₀ := div_nonneg (mul_nonneg (le_max_right _ _) hk) hb.le
  have h1 := ever_le_classes X' hcov (w := fun _ => 0) (fun _ => le_rfl) (own_apart X')
    (fun j => if j = j₀ then max (x - s) 0 * (1 - ρ ^ 2) / X.ib j₀ else (1 - X.ib j) / X.ib j) (fun j => ?_)
    (fun j => ?_) fun j => ?_
  · refine h1.trans ?_
    rw [← add_sum_erase univ _ (mem_univ j₀)]
    have h2 : X'.δ j₀ * min 1 (X'.L₀ * if j₀ = j₀ then max (x - s) 0 * (1 - ρ ^ 2) / X.ib j₀ else
        (1 - X.ib j₀) / X.ib j₀) ≤ (1 - x) ^ n * (X.L₀ * (max (x - s) 0 * (1 - ρ ^ 2)) / X.ib j₀) := by
      show (if j₀ = j₀ then (1 - x) ^ n else X.δ j₀) * min 1 (X.L₀ * _) ≤ _
      simp only [ite_true]
      refine mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (le_of_eq ?_)) (pow_nonneg (by linarith) n)
      ring
    have h3 : ∑ j ∈ univ.erase j₀, X'.δ j * min 1 (X'.L₀ * if j = j₀ then max (x - s) 0 * (1 - ρ ^ 2) / X.ib j₀ else
        (1 - X.ib j) / X.ib j) = ∑ j ∈ univ.erase j₀, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := ne_of_mem_erase hj
      show (if j = j₀ then (1 - x) ^ n else X.δ j) * min 1 (X.L₀ * _) = _
      simp only [hj', ite_false]
    have h4 : X'.L₀ = X.L₀ := rfl
    have h5 : X'.δ' = X.δ' := rfl
    linarith
  · by_cases hj : j = j₀
    · simp only [hj, ite_true]; exact hq
    · simp only [hj, ite_false]; exact (ratio_eq X j).2
  · by_cases hj : j = j₀
    · subst hj
      simp only [ite_true]
      show max (x + (1 - x) * ρ ^ 2 - X.ib j) 0 ≤ _ * X.ib j
      rw [hm, div_mul_cancel₀ _ hb.ne']
    · simp only [hj, ite_false]; exact (ratio_eq X j).1
  · by_cases hj : j = j₀
    · simp only [hj, ite_true]; exact hq
    · simp only [hj, ite_false]; exact (ratio_eq X j).2

end Classes

/-! ## 2. Work labeled low (Section S5.13, short bound 10) -/

section Labels
variable {ι : Type} [Fintype ι]

open Classical in
/-- (helper) `Top_m` of work that is at least `0` is at most its sum. -/
theorem topSum_le_sum {m : ℕ} (hm : m ≤ Fintype.card ι) {H : ι → ℝ} (hH : ∀ p, 0 ≤ H p) : topSum m H ≤ ∑ p, H p := by
  exact (topSum_le_iff m H _ hm).mpr fun A _ => sum_le_sum_of_subset_of_nonneg (subset_univ A) fun p _ _ => hH p

/-- **Work labeled low: the bound (Section S5.13(10)).** In a round let `e p` be the exposure of party `p` that is
labeled low, and `H p`, between `0` and `e p`, the part of it whose true class is high, with `∑ H_p ≤ r̄ ∑ e_p` for
the certified bound `r̄`. At `c_low` a unit of truly low work and `c_high ≥ c_low` a unit of truly high work, the
deliberate charge of that work, `Top_m` of what each party's work costs, is at most `c_low Top_m(e) + (c_high − c_low)
min(Top_m(e), r̄ E_low)`. -/
theorem labeled_low_le {m : ℕ} (hm : m ≤ Fintype.card ι) (e H : ι → ℝ) (cl ch rb : ℝ) (hcl : 0 ≤ cl) (hch : cl ≤ ch)
    (hH0 : ∀ p, 0 ≤ H p) (hHe : ∀ p, H p ≤ e p) (hr : ∑ p, H p ≤ rb * ∑ p, e p) :
    topSum m (fun p => cl * (e p - H p) + ch * H p) ≤
      cl * topSum m e + (ch - cl) * min (topSum m e) (rb * ∑ p, e p) := by
  classical
  have h1 : (fun p => cl * (e p - H p) + ch * H p) = fun p => cl * e p + (ch - cl) * H p := by
    funext p; ring
  rw [h1]
  refine (topSum_add_le m _ _).trans ?_
  rw [topSum_smul m e cl hcl, topSum_smul m H (ch - cl) (by linarith)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by linarith))
  · exact topSum_mono m H e hHe
  · exact (topSum_le_sum hm hH0).trans hr

/-- **Work labeled low: the bound is attained (Section S5.13(10)).** Whatever the exposures labeled low and the bound
`r̄ ≥ 0`, there is work of the high class within them, `∑ H_p ≤ r̄ ∑ e_p`, whose deliberate charge is exactly
`c_low Top_m(e) + (c_high − c_low) min(Top_m(e), r̄ E_low)`: the `m` largest parties hold all of it. -/
theorem labeled_low_attained {m : ℕ} (hm : m ≤ Fintype.card ι) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (cl ch rb : ℝ)
    (hcl : 0 ≤ cl) (hch : cl ≤ ch) (hrb : 0 ≤ rb) :
    ∃ (A : Finset ι) (H : ι → ℝ), A.card = m ∧ (∀ p, 0 ≤ H p) ∧ (∀ p, H p ≤ e p) ∧ (∀ p ∉ A, H p = 0) ∧
      ∑ p, H p = min (topSum m e) (rb * ∑ p, e p) ∧ ∑ p, H p ≤ rb * ∑ p, e p ∧
        topSum m (fun p => cl * (e p - H p) + ch * H p) =
          cl * topSum m e + (ch - cl) * min (topSum m e) (rb * ∑ p, e p) := by
  classical
  obtain ⟨A, hA, hAe⟩ := exists_topSum_eq m e hm
  have hE : 0 ≤ ∑ p, e p := sum_nonneg fun p _ => he p
  have hT := topSum_nonneg hm he
  set q := min (topSum m e) (rb * ∑ p, e p) with hq
  have hq0 : 0 ≤ q := le_min hT (mul_nonneg hrb hE)
  have hqT : q ≤ topSum m e := min_le_left _ _
  have ht0 : 0 ≤ q / topSum m e := div_nonneg hq0 hT
  have ht1 : q / topSum m e ≤ 1 := div_le_one_of_le₀ hqT hT
  have htT : q / topSum m e * topSum m e = q := by
    rcases hT.eq_or_lt with h | h
    · rw [← h, mul_zero]; exact (le_antisymm (hqT.trans h.symm.le) hq0).symm
    · exact div_mul_cancel₀ _ h.ne'
  set H : ι → ℝ := fun p => if p ∈ A then q / topSum m e * e p else 0 with hH
  have hHA : ∑ p ∈ A, H p = q := by
    calc ∑ p ∈ A, H p = ∑ p ∈ A, q / topSum m e * e p := sum_congr rfl fun p hp => by simp only [hH, hp, ite_true]
      _ = q := by rw [← mul_sum, hAe, htT]
  have hH0 : ∀ p, 0 ≤ H p := fun p => by
    simp only [hH]; split_ifs
    · exact mul_nonneg ht0 (he p)
    · exact le_rfl
  have hHe : ∀ p, H p ≤ e p := fun p => by
    simp only [hH]; split_ifs
    · exact mul_le_of_le_one_left (he p) ht1
    · exact he p
  have hHn : ∀ p ∉ A, H p = 0 := fun p hp => by simp only [hH, hp, ite_false]
  have hHs : ∑ p, H p = q := by
    rw [← hHA]; exact (sum_subset (subset_univ A) fun p _ hp => hHn p hp).symm
  have hHr : ∑ p, H p ≤ rb * ∑ p, e p := hHs.le.trans (min_le_right _ _)
  refine ⟨A, H, hA, hH0, hHe, hHn, hHs, hHr, le_antisymm (labeled_low_le hm e H cl ch rb hcl hch hH0 hHe hHr) ?_⟩
  refine le_trans (le_of_eq ?_) (le_topSum m _ A hA)
  calc cl * topSum m e + (ch - cl) * q = cl * ∑ p ∈ A, e p + (ch - cl) * ∑ p ∈ A, H p := by rw [hAe, hHA]
    _ = ∑ p ∈ A, (cl * (e p - H p) + ch * H p) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by ring

/-- **Charging the pooled share by the unit is too low (Section S5.13(10)).** Whenever some truly high work is allowed
for (`0 < r̄ < 1`), the two classes are charged differently, and some of the exposure labeled low lies outside the `m`
largest parties, there is work of the high class within the certified share whose deliberate charge is above `c_low +
r̄ (c_high − c_low)` a unit of `Top_m(e)`. -/
theorem pooled_charge_too_low {m : ℕ} (hm : m ≤ Fintype.card ι) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (cl ch rb : ℝ)
    (hcl : 0 ≤ cl) (hch : cl < ch) (hr0 : 0 < rb) (hr1 : rb < 1) (hT : 0 < topSum m e)
    (hTE : topSum m e < ∑ p, e p) :
    ∃ H : ι → ℝ, (∀ p, 0 ≤ H p) ∧ (∀ p, H p ≤ e p) ∧ ∑ p, H p ≤ rb * ∑ p, e p ∧
      (cl + rb * (ch - cl)) * topSum m e < topSum m (fun p => cl * (e p - H p) + ch * H p) := by
  obtain ⟨_, H, _, h0, h1, _, _, h2, h3⟩ := labeled_low_attained hm e he cl ch rb hcl hch.le hr0.le
  refine ⟨H, h0, h1, h2, ?_⟩
  rw [h3]
  have h4 : rb * topSum m e < min (topSum m e) (rb * ∑ p, e p) :=
    lt_min (by nlinarith) (mul_lt_mul_of_pos_left hTE hr0)
  have h5 := mul_lt_mul_of_pos_left h4 (sub_pos.mpr hch)
  linarith

/-- **A share bounded on each party's own work (Section S5.13(10)).** Where `H_p ≤ r̄ e_p` for each party, and not
only in all, `c_low + r̄ (c_high − c_low)` a unit of `Top_m(e)` covers the deliberate charge. -/
theorem own_share_covered {m : ℕ} (e H : ι → ℝ) (cl ch rb : ℝ) (hcl : 0 ≤ cl) (hch : cl ≤ ch) (hrb : 0 ≤ rb)
    (hr : ∀ p, H p ≤ rb * e p) :
    topSum m (fun p => cl * (e p - H p) + ch * H p) ≤ (cl + rb * (ch - cl)) * topSum m e := by
  classical
  rw [← topSum_smul m e _ (add_nonneg hcl (mul_nonneg hrb (sub_nonneg.mpr hch)))]
  refine topSum_mono m _ _ fun p => ?_
  have := mul_le_mul_of_nonneg_left (hr p) (sub_nonneg.mpr hch)
  linarith

end Labels

/-! ## 3. A capture that seats others (Section S5.13, short bound 9) -/

section Seats
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Fintype ι]

open Classical in
/-- (helper) The sum over first captures, for any relation that is reflexive and transitive, and up to any time `T`. -/
theorem seated_capture_upto [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (σ : ι → Ω → WithTop ℕ)
    (hσ : ∀ f, IsStoppingTime F (σ f)) (R : ι → ι → Prop) (hrefl : ∀ f, R f f) (htrans : ∀ f g h, R f g → R g h → R f h)
    (H : ι → Set Ω) (hH : ∀ g, MeasurableSet (H g)) (h π : ι → ℝ) (h0 : ∀ g, 0 ≤ h g)
    (hharm : ∀ g, ∀ᵐ ω ∂μ, σ g ω ≠ ⊤ → (μ⟦H g|(hσ g).measurableSpace⟧) ω ≤ h g) (T : WithTop ℕ)
    (hπ : ∀ f, μ.real {ω | σ f ω < T ∧ ∀ g, R g f → σ f ω ≤ σ g ω} ≤ π f) :
    μ.real (⋃ g, H g ∩ {ω | σ g ω < T}) ≤ ∑ f, π f * ∑ g ∈ univ.filter (R f), h g := by
  have hπ0 : ∀ f, 0 ≤ π f := fun f => measureReal_nonneg.trans (hπ f)
  set P : ι → Set Ω := fun f => {ω | σ f ω < T ∧ ∀ g, R g f → σ f ω ≤ σ g ω} with hP
  set C : ι → ι → Set Ω := fun f g => P f ∩ {ω | σ f ω ≤ σ g ω} ∩ {ω | σ g ω < T} with hC
  have hPm : ∀ f, MeasurableSet[(hσ f).measurableSpace] (P f) := fun f => by
    have h1 : P f = {ω | σ f ω < T} ∩ ⋂ g, {ω | R g f → σ f ω ≤ σ g ω} := by
      ext ω; simp [hP]
    rw [h1]
    refine (measurableSet_lt (hσ f).measurable measurable_const).inter (MeasurableSet.iInter fun g => ?_)
    by_cases h2 : R g f
    · simp only [h2, true_imp_iff]; exact (hσ f).measurableSet_le_stopping_time (hσ g)
    · simp [h2]
  have hCm : ∀ f g, MeasurableSet[(hσ g).measurableSpace] (C f g) := fun f g =>
    (((hσ f).measurableSet_min_iff (hσ g) _).mp ((hσ f).measurableSet_inter_le (hσ g) (P f) (hPm f))).2.inter
      (measurableSet_lt (hσ g).measurable measurable_const)
  -- the first captured among the functions that reach `g`
  have hsub : (⋃ g, H g ∩ {ω | σ g ω < T}) ⊆ ⋃ f, ⋃ g ∈ univ.filter (R f), H g ∩ C f g := by
    intro ω hω
    obtain ⟨g, hg, hgT⟩ := Set.mem_iUnion.mp hω
    obtain ⟨f, hf, hmin⟩ := exists_min_image (univ.filter fun f => R f g) (fun f => σ f ω)
      ⟨g, mem_filter.mpr ⟨mem_univ g, hrefl g⟩⟩
    have h1 : R f g := (mem_filter.mp hf).2
    have h2 : σ f ω ≤ σ g ω := hmin g (mem_filter.mpr ⟨mem_univ g, hrefl g⟩)
    refine Set.mem_iUnion.mpr ⟨f, Set.mem_iUnion₂.mpr ⟨g, mem_filter.mpr ⟨mem_univ g, h1⟩, hg, ⟨⟨?_, ?_⟩, h2⟩, hgT⟩⟩
    · exact h2.trans_lt hgT
    · exact fun k hk => hmin k (mem_filter.mpr ⟨mem_univ k, htrans k f g hk h1⟩)
  have h1 : ∀ f g, μ (H g ∩ C f g) ≤ ENNReal.ofReal (π f * h g) := fun f g => by
    refine (CaptureHorizon.captured_harm_le F (σ g) (hσ g) (H g) (hH g) (h g) (hharm g) (C f g) (hCm f g)
      fun ω (hω : ω ∈ C f g) => ne_top_of_lt hω.2).trans ?_
    rw [mul_comm, ENNReal.ofReal_mul (hπ0 f)]
    refine mul_le_mul_left ?_ _
    refine (measure_mono (t := P f) fun ω (hω : ω ∈ C f g) => hω.1.1).trans ?_
    rw [← ofReal_measureReal (μ := μ) (s := P f)]; exact ENNReal.ofReal_le_ofReal (hπ f)
  have h2 : μ (⋃ g, H g ∩ {ω | σ g ω < T}) ≤ ENNReal.ofReal (∑ f, π f * ∑ g ∈ univ.filter (R f), h g) := by
    refine (measure_mono hsub).trans ((measure_iUnion_fintype_le μ _).trans ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun f _ => mul_nonneg (hπ0 f) (sum_nonneg fun g _ => h0 g)]
    refine sum_le_sum fun f _ => (measure_biUnion_finset_le _ _).trans ?_
    rw [mul_sum, ENNReal.ofReal_sum_of_nonneg fun g _ => mul_nonneg (hπ0 f) (h0 g)]
    exact sum_le_sum fun g _ => h1 f g
  exact ENNReal.toReal_le_of_le_ofReal
    (sum_nonneg fun f _ => mul_nonneg (hπ0 f) (sum_nonneg fun g _ => h0 g)) h2

open Classical in
/-- **A capture that seats others (Section S5.13(9); Proposition 10.24(e), last sentence).** `seats f g` says that
holding `f` lets its holder take `g` beyond the entries that `g` is certified at; the relation is closed under chains,
each function with itself. `σ f` is the round in which `f` is captured, `⊤` if never, decided by what is known then.
`H g` is a severe harm through `g`, which needs `g` captured, and given every history at that capture has chance at
most `h g` (Proposition 10.24). Let `π f` bound the chance that `f` is ever captured while no function that reaches it
was captured in an earlier round. Then the chance of a severe harm through a captured function, ever, is at most the
sum over `f` of `π_f` times the sum of `h_g` over the functions `g` that `f` reaches. -/
theorem seated_capture_charge [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (σ : ι → Ω → WithTop ℕ)
    (hσ : ∀ f, IsStoppingTime F (σ f)) (seats : ι → ι → Prop) (H : ι → Set Ω) (hH : ∀ g, MeasurableSet (H g))
    (hcap : ∀ g, ∀ ω ∈ H g, σ g ω ≠ ⊤) (h π : ι → ℝ) (h0 : ∀ g, 0 ≤ h g)
    (hharm : ∀ g, ∀ᵐ ω ∂μ, σ g ω ≠ ⊤ → (μ⟦H g|(hσ g).measurableSpace⟧) ω ≤ h g)
    (hπ : ∀ f, μ.real {ω | σ f ω ≠ ⊤ ∧ ∀ g, g ≠ f → Relation.ReflTransGen seats g f → ¬ σ g ω < σ f ω} ≤ π f) :
    μ.real (⋃ g, H g) ≤ ∑ f, π f * ∑ g ∈ univ.filter (Relation.ReflTransGen seats f), h g := by
  have h1 := seated_capture_upto (μ := μ) F σ hσ (Relation.ReflTransGen seats) (fun _ => .refl)
    (fun _ _ _ h1 h2 => h1.trans h2) H hH h π h0 hharm ⊤ fun f => ?_
  · refine le_trans (le_of_eq ?_) h1
    congr 1
    refine Set.iUnion_congr fun g => (Set.inter_eq_left.mpr fun ω hω => ?_).symm
    exact lt_top_iff_ne_top.mpr (hcap g ω hω)
  · refine le_trans (le_of_eq ?_) (hπ f)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, lt_top_iff_ne_top, not_lt]
    refine and_congr_right fun _ => ⟨fun h g _ hg => h g hg, fun h g hg => ?_⟩
    by_cases h2 : g = f
    · rw [h2]
    · exact h g h2 hg

open Classical in
/-- **The same over a horizon (Section S5.13(9) with Proposition 10.24(e)).** If `π_f(T)` bounds the chance that `f`
is captured in the first `T` rounds while no function that reaches it was captured in an earlier round, the chance of
a severe harm, ever, through a function captured in those rounds is at most the same sum with `π_f(T)` in place of
`π_f`. -/
theorem seated_capture_over_horizon [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (σ : ι → Ω → WithTop ℕ)
    (hσ : ∀ f, IsStoppingTime F (σ f)) (seats : ι → ι → Prop) (H : ι → Set Ω) (hH : ∀ g, MeasurableSet (H g))
    (h : ι → ℝ) (T : ℕ) (πT : ι → ℝ) (h0 : ∀ g, 0 ≤ h g)
    (hharm : ∀ g, ∀ᵐ ω ∂μ, σ g ω ≠ ⊤ → (μ⟦H g|(hσ g).measurableSpace⟧) ω ≤ h g)
    (hπ : ∀ f, μ.real {ω | σ f ω < T ∧ ∀ g, g ≠ f → Relation.ReflTransGen seats g f → ¬ σ g ω < σ f ω} ≤ πT f) :
    μ.real (⋃ g, H g ∩ {ω | σ g ω < T}) ≤
      ∑ f, πT f * ∑ g ∈ univ.filter (Relation.ReflTransGen seats f), h g := by
  refine seated_capture_upto (μ := μ) F σ hσ (Relation.ReflTransGen seats) (fun _ => .refl)
    (fun _ _ _ h1 h2 => h1.trans h2) H hH h πT h0 hharm T fun f => le_trans (le_of_eq ?_) (hπ f)
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, not_lt]
  refine and_congr_right fun _ => ⟨fun h g _ hg => h g hg, fun h g hg => ?_⟩
  by_cases h2 : g = f
  · rw [h2]
  · exact h g h2 hg

end Seats

end Veil.ShortBounds
