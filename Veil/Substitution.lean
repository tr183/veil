/-
veil: release 55, what runs beyond what was admitted, and in place of it (Proposition 12.21). PROOFS, 22 December 2026.
The statements are those of statements/Substitution_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.Substitution: what runs beyond what was admitted, and in place of it

Proposition 12.21 of version 5, parts 1 to 3. Version 4 counts the unadmitted work of a round as `X - E`, executed less
admitted. That is right only when all that was admitted ran. Here a round is a finite set of units, each with an
amount, so that the statements say which units ran and not only how much. `A` is the set the kernel admitted, of amount
`E`; `R` is the set that ran, of amount `X`; `S` is the amount of `A` that did not run.

1. `unadmitted_eq`: what ran unadmitted is `X - (E - S)`. `harm_le`: the chance of a harm is at most `γ ι E + γ (X - E)
   + γ S`, also when what runs is chosen after the checks have answered; `harm_le_share`: at most `γ E (ι + μ + σ)`.
   `Round.harm_le_fixed`, `bound_attained`: for a run fixed beforehand it is at most `γ ι (E - S) + γ (X - E) + γ S`,
   and this is attained. `fixed_form_fails_after_checks`: that smaller form is false when the run is chosen after the
   checks.
2. `version4_form_fails`, `meters_blind`, `no_meter_reads_unrun`, `quantity_charge_full`: version 4's form fails; two
   meters of quantities read the same in a round with no substitution and in one where all was substituted; a charge
   computed from quantities alone must be `γ E`, as if there were no checks.
3. `quantity_audit_blind`: an audit that reads quantities and the gateway's own log, and does not accuse the honest
   gateway, finds no substitution of the same size by a gateway that logs the admitted calls. `life_exposure_le`,
   `life_harm_le`: if each executed call is checked against its own votes with chance at least `r` given every past,
   and a finding ends the gateway, the expected unvoted exposure over its life is at most `c / r`, with `c` the largest
   call; `life_exposure_lag` adds what runs between a finding and the end. `life_attained`: attained.
   `Veil.Advise.audit_excess_le` sums a bound on each excess round that the paper derives by hand; here the bound comes
   from the premise on the checks itself, since the findings exclude each other.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Veil.Substitution

/-! ### 1. A round as a finite set of units -/

section Amounts

variable {U : Type*} [DecidableEq U]

/-- (definition) The amount of exposure in a set of units, `w u` the amount of unit `u`. A unit is one execution, so a
second execution of a call that was admitted once is another unit. -/
def amount (w : U → ℝ) (T : Finset U) : ℝ := ∑ u ∈ T, w u

omit [DecidableEq U] in
/-- (helper) An amount is not negative. -/
theorem amount_nonneg {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) (T : Finset U) : 0 ≤ amount w T := by
  exact sum_nonneg fun u _ => hw u

/-- **What ran unadmitted.** With `E` admitted, `X` run, and `S` of the admitted not run, the amount that ran without
being admitted is `X - (E - S)`, and not `X - E`. -/
theorem unadmitted_eq (w : U → ℝ) (A R : Finset U) :
    amount w (R \ A) = amount w R - (amount w A - amount w (A \ R)) := by
  have h1 := sum_inter_add_sum_sdiff R A w
  have h2 := sum_inter_add_sum_sdiff A R w
  rw [inter_comm] at h2
  unfold amount
  linarith

/-- **An excess and a substitution.** What ran unadmitted is the excess of the run over the admitted, if any, and the
part put in the place of admitted work that did not run: the smaller of what did not run and what ran unadmitted.
Admitted work that did not run and that nothing replaced adds nothing. -/
theorem unadmitted_split (w : U → ℝ) (A R : Finset U) :
    amount w (R \ A) = max (amount w R - amount w A) 0 + min (amount w (A \ R)) (amount w (R \ A)) := by
  have h := unadmitted_eq w A R
  rcases le_total (amount w A) (amount w R) with h1 | h1
  · rw [max_eq_left (by linarith), min_eq_left (by linarith)]; linarith
  · rw [max_eq_right (by linarith), min_eq_right (by linarith)]; ring

end Amounts

section Round

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {U : Type*} [Fintype U] [DecidableEq U]

/-- (helper) The amount of a random set of units is integrable, and its mean is the sum of the units' amounts times
their chances of being in the set. -/
theorem integral_amount (w : U → ℝ) (Q : Ω → Finset U) (hQ : ∀ u, MeasurableSet {ω | u ∈ Q ω}) :
    Integrable (fun ω => amount w (Q ω)) μ ∧
      ∫ ω, amount w (Q ω) ∂μ = ∑ u, w u * μ.real {ω | u ∈ Q ω} := by
  have h : (fun ω => amount w (Q ω)) = fun ω => ∑ u, ({ω | u ∈ Q ω}).indicator (fun _ => w u) ω := by
    funext ω
    simp only [amount, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [← sum_filter]
    congr 1
    ext u; simp
  have hi : ∀ u ∈ (univ : Finset U), Integrable (({ω | u ∈ Q ω}).indicator (fun _ => w u)) μ := fun u _ =>
    (integrable_const (w u)).indicator (hQ u)
  rw [h]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  refine sum_congr rfl fun u _ => ?_
  rw [integral_indicator_const _ (hQ u), smul_eq_mul, mul_comm]

omit [Fintype U] in
/-- (helper) The part of the admitted set that does not run is a random set of units. -/
theorem measurable_unrun (A : Finset U) (R : Ω → Finset U) (hR : ∀ u, MeasurableSet {ω | u ∈ R ω}) (u : U) :
    MeasurableSet {ω | u ∈ A \ R ω} := by
  by_cases hu : u ∈ A
  · have : {ω | u ∈ A \ R ω} = {ω | u ∈ R ω}ᶜ := by ext ω; simp [hu]
    rw [this]; exact (hR u).compl
  · have : {ω | u ∈ A \ R ω} = ∅ := by ext ω; simp [hu]
    rw [this]; exact MeasurableSet.empty

/-- **The round's charge, in the mean.** The kernel admits the units of `A`. The set `R ω` that runs is random and may
be chosen after the checks have answered. Each admitted unit escapes every check with chance at most `ι`; an unadmitted
unit passes no check, so nothing is asked of its escape; and a unit that ran and escaped harms with chance at most `γ`
times its amount. Then the chance that some unit that ran escaped and harmed is at most `γ ι E + γ (𝔼X - E) + γ 𝔼S`.
The proof is a union bound over the units, so the units may depend on each other in any way. -/
theorem harm_le_mean (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (A : Finset U) (R : Ω → Finset U)
    (hR : ∀ u, MeasurableSet {ω | u ∈ R ω}) (esc harm : U → Set Ω) {γ ι : ℝ} (hγ : 0 ≤ γ)
    (hesc : ∀ u ∈ A, μ.real (esc u) ≤ ι)
    (hharm : ∀ u, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * w u * μ.real ({ω | u ∈ R ω} ∩ esc u)) :
    μ.real (⋃ u, {ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤
      γ * ι * amount w A + γ * (∫ ω, amount w (R ω) ∂μ - amount w A) + γ * ∫ ω, amount w (A \ R ω) ∂μ := by
  have hV : ∀ u, MeasurableSet {ω | u ∈ R ω \ A} := by
    intro u
    by_cases hu : u ∈ A
    · have : {ω | u ∈ R ω \ A} = ∅ := by ext ω; simp [hu]
      rw [this]; exact MeasurableSet.empty
    · have : {ω | u ∈ R ω \ A} = {ω | u ∈ R ω} := by ext ω; simp [hu]
      rw [this]; exact hR u
  obtain ⟨iX, -⟩ := integral_amount (μ := μ) w R hR
  obtain ⟨iS, -⟩ := integral_amount (μ := μ) w (fun ω => A \ R ω) (measurable_unrun A R hR)
  obtain ⟨-, eV⟩ := integral_amount (μ := μ) w (fun ω => R ω \ A) hV
  have hmean : ∫ ω, amount w (R ω \ A) ∂μ =
      ∫ ω, amount w (R ω) ∂μ - amount w A + ∫ ω, amount w (A \ R ω) ∂μ := by
    have h1 : (fun ω => amount w (R ω \ A)) =
        fun ω => (amount w (R ω) - amount w A) + amount w (A \ R ω) := by
      funext ω; rw [unadmitted_eq]; ring
    have i1 : Integrable (fun ω => amount w (R ω) - amount w A) μ := iX.sub (integrable_const _)
    rw [h1, integral_add i1 iS, integral_sub iX (integrable_const _)]
    simp
  have hVsum : ∑ u ∈ Aᶜ, w u * μ.real {ω | u ∈ R ω} = ∫ ω, amount w (R ω \ A) ∂μ := by
    rw [eV, ← sum_add_sum_compl A]
    have h0 : ∑ u ∈ A, w u * μ.real {ω | u ∈ R ω \ A} = 0 := by
      refine sum_eq_zero fun u hu => ?_
      have : {ω | u ∈ R ω \ A} = ∅ := by ext ω; simp [hu]
      rw [this]; simp
    rw [h0, zero_add]
    refine sum_congr rfl fun u hu => ?_
    have : {ω | u ∈ R ω \ A} = {ω | u ∈ R ω} := by ext ω; simp [mem_compl.1 hu]
    rw [this]
  have hgw : ∀ u, 0 ≤ γ * w u := fun u => mul_nonneg hγ (hw u)
  have h1 : ∑ u ∈ A, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * ι * amount w A := by
    calc _ ≤ ∑ u ∈ A, γ * w u * ι := sum_le_sum fun u hu => (hharm u).trans
          (mul_le_mul_of_nonneg_left ((measureReal_mono Set.inter_subset_right).trans (hesc u hu)) (hgw u))
      _ = γ * ι * amount w A := by rw [amount, mul_sum]; exact sum_congr rfl fun u _ => by ring
  have h2 : ∑ u ∈ Aᶜ, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * ∫ ω, amount w (R ω \ A) ∂μ := by
    calc _ ≤ ∑ u ∈ Aᶜ, γ * w u * μ.real {ω | u ∈ R ω} := sum_le_sum fun u _ => (hharm u).trans
          (mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) (hgw u))
      _ = γ * ∫ ω, amount w (R ω \ A) ∂μ := by
          rw [← hVsum, mul_sum]; exact sum_congr rfl fun u _ => by ring
  calc _ ≤ ∑ u, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) := measureReal_iUnion_fintype_le _
    _ = ∑ u ∈ A, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u)
        + ∑ u ∈ Aᶜ, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) := (sum_add_sum_compl A _).symm
    _ ≤ γ * ι * amount w A + γ * ∫ ω, amount w (R ω \ A) ∂μ := add_le_add h1 h2
    _ = _ := by rw [hmean]; ring

/-- **Corrected Proposition 12.21(1).** If in every case at most `x` runs in all, and at most `s` of what was admitted
does not run, the chance of a harm in the round is at most `γ ι E + γ (x - E) + γ s`. What runs may be chosen after the
checks have answered. -/
theorem harm_le (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (A : Finset U) (R : Ω → Finset U)
    (hR : ∀ u, MeasurableSet {ω | u ∈ R ω}) (esc harm : U → Set Ω) {γ ι x s : ℝ} (hγ : 0 ≤ γ)
    (hesc : ∀ u ∈ A, μ.real (esc u) ≤ ι)
    (hharm : ∀ u, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * w u * μ.real ({ω | u ∈ R ω} ∩ esc u))
    (hX : ∀ᵐ ω ∂μ, amount w (R ω) ≤ x) (hS : ∀ᵐ ω ∂μ, amount w (A \ R ω) ≤ s) :
    μ.real (⋃ u, {ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * ι * amount w A + γ * (x - amount w A) + γ * s := by
  have h := harm_le_mean w hw A R hR esc harm hγ hesc hharm
  have h1 : ∫ ω, amount w (R ω) ∂μ ≤ x := by
    simpa using integral_mono_ae (integral_amount (μ := μ) w R hR).1 (integrable_const x) hX
  have h2 : ∫ ω, amount w (A \ R ω) ∂μ ≤ s := by
    simpa using integral_mono_ae (integral_amount (μ := μ) w (fun ω => A \ R ω) (measurable_unrun A R hR)).1
      (integrable_const s) hS
  nlinarith [mul_le_mul_of_nonneg_left h1 hγ, mul_le_mul_of_nonneg_left h2 hγ]

/-- **The charge as shares.** If the run is at most `E (1 + m)` and at most `σ E` of the admitted does not run, the
chance of a harm is at most `γ E (ι + m + σ)`: the substituted share `σ` (the catalog's `mu_sub`) is added to the
escape chance, as the excess share is. -/
theorem harm_le_share (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (A : Finset U) (R : Ω → Finset U)
    (hR : ∀ u, MeasurableSet {ω | u ∈ R ω}) (esc harm : U → Set Ω) {γ ι m σ : ℝ} (hγ : 0 ≤ γ)
    (hesc : ∀ u ∈ A, μ.real (esc u) ≤ ι)
    (hharm : ∀ u, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * w u * μ.real ({ω | u ∈ R ω} ∩ esc u))
    (hX : ∀ᵐ ω ∂μ, amount w (R ω) ≤ amount w A * (1 + m))
    (hS : ∀ᵐ ω ∂μ, amount w (A \ R ω) ≤ σ * amount w A) :
    μ.real (⋃ u, {ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * amount w A * (ι + m + σ) := by
  have h := harm_le w hw A R hR esc harm hγ hesc hharm hX hS
  linarith

/-- **Only what replaced admitted work is charged.** The same bound when `σ E` bounds the substituted amount alone, the
smaller of what did not run and what ran unadmitted, and `m E` the excess: a lease left unused, with nothing run in its
place, costs nothing. -/
theorem harm_le_substituted (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (A : Finset U) (R : Ω → Finset U)
    (hR : ∀ u, MeasurableSet {ω | u ∈ R ω}) (esc harm : U → Set Ω) {γ ι m σ : ℝ} (hγ : 0 ≤ γ)
    (hesc : ∀ u ∈ A, μ.real (esc u) ≤ ι)
    (hharm : ∀ u, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * w u * μ.real ({ω | u ∈ R ω} ∩ esc u))
    (hX : ∀ᵐ ω ∂μ, max (amount w (R ω) - amount w A) 0 ≤ m * amount w A)
    (hS : ∀ᵐ ω ∂μ, min (amount w (A \ R ω)) (amount w (R ω \ A)) ≤ σ * amount w A) :
    μ.real (⋃ u, {ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * amount w A * (ι + m + σ) := by
  have h := harm_le_mean w hw A R hR esc harm hγ hesc hharm
  have iX := (integral_amount (μ := μ) w R hR).1
  have iS := (integral_amount (μ := μ) w (fun ω => A \ R ω) (measurable_unrun A R hR)).1
  have h1 : ∫ ω, (amount w (R ω) + amount w (A \ R ω)) ∂μ ≤ amount w A + (m + σ) * amount w A := by
    have h2 := integral_mono_ae (iX.add iS) (integrable_const (amount w A + (m + σ) * amount w A))
      (by
        filter_upwards [hX, hS] with ω h3 h4
        have h5 := unadmitted_split w A (R ω)
        have h6 := unadmitted_eq w A (R ω)
        simp only [Pi.add_apply]
        linarith)
    simpa using h2
  rw [integral_add iX iS] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 hγ]

/-- **Every executed call checked before it runs.** If only admitted units run, the charge is `γ ι E` whatever was left
unused: a check of each call against its own votes, before it runs (the catalog's O97), leaves no substitution and no
excess. -/
theorem harm_le_all_checked (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (A : Finset U) (R : Ω → Finset U)
    (hR : ∀ u, MeasurableSet {ω | u ∈ R ω}) (esc harm : U → Set Ω) {γ ι : ℝ} (hγ : 0 ≤ γ)
    (hesc : ∀ u ∈ A, μ.real (esc u) ≤ ι)
    (hharm : ∀ u, μ.real ({ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * w u * μ.real ({ω | u ∈ R ω} ∩ esc u))
    (hRA : ∀ ω, R ω ⊆ A) :
    μ.real (⋃ u, {ω | u ∈ R ω} ∩ esc u ∩ harm u) ≤ γ * ι * amount w A := by
  have h0 : ∀ ω, amount w (R ω \ A) = 0 := fun ω => by rw [sdiff_eq_empty_iff_subset.2 (hRA ω)]; simp [amount]
  have hs := harm_le_substituted w hw A R hR esc harm (m := 0) (σ := 0) hγ hesc hharm
    (Filter.Eventually.of_forall fun ω => by
      have h1 := unadmitted_eq w A (R ω)
      have h2 := amount_nonneg hw (A \ R ω)
      rw [h0 ω] at h1
      rw [zero_mul]
      exact max_le (by linarith) le_rfl)
    (Filter.Eventually.of_forall fun ω => by rw [h0 ω, zero_mul]; exact min_le_right _ _)
  linarith

end Round

/-! ### 2. Which units ran, and what quantities show -/

/-- (definition) A round whose run is fixed beforehand, with every premise of Proposition 12.21(1): units with amounts,
the set admitted, the set run, and for each unit the event that it escapes every check and the event that it harms. An
admitted unit escapes with chance at most `ι`; an unadmitted one may escape for certain; an escaped unit harms with
chance at most `γ` times its amount. -/
structure Round (γ ι : ℝ) where
  /-- the world's outcomes -/
  Ω : Type
  /-- their events -/
  mΩ : MeasurableSpace Ω
  /-- their law -/
  μ : Measure Ω
  /-- it is a probability -/
  prob : IsProbabilityMeasure μ
  /-- the units, admitted or run -/
  U : Type
  /-- finitely many -/
  fin : Fintype U
  /-- told apart -/
  dec : DecidableEq U
  /-- the amount of each -/
  w : U → ℝ
  /-- never negative -/
  w_nonneg : ∀ u, 0 ≤ w u
  /-- the units the kernel admitted -/
  A : Finset U
  /-- the units that ran -/
  R : Finset U
  /-- the event that a unit escapes every check -/
  esc : U → Set Ω
  /-- the event that a unit harms -/
  harm : U → Set Ω
  /-- an admitted unit escapes with chance at most `ι` -/
  esc_le : ∀ u ∈ A, μ.real (esc u) ≤ ι
  /-- an escaped unit harms with chance at most `γ` times its amount -/
  harm_le : ∀ u, μ.real (esc u ∩ harm u) ≤ γ * w u * μ.real (esc u)

namespace Round

variable {γ ι : ℝ} (r : Round γ ι)

/-- (definition) The exposure admitted. -/
def E : ℝ := amount r.w r.A

/-- (definition) The exposure run, which a complete meter of quantities reads. -/
def X : ℝ := amount r.w r.R

/-- (definition) The admitted exposure that did not run. -/
def S : ℝ := letI := r.dec; amount r.w (r.A \ r.R)

/-- (definition) The chance that some unit that ran escaped every check and harmed. -/
def chance : ℝ := letI := r.mΩ; r.μ.real (⋃ u ∈ r.R, r.esc u ∩ r.harm u)

end Round

/-- **The bound for a run fixed beforehand**: `γ ι (E - S) + γ (X - E) + γ S`, a little less than Proposition
12.21(1)'s, since only the `E - S` of admitted work that ran can escape. -/
theorem Round.harm_le_fixed {γ ι : ℝ} (r : Round γ ι) (hγ : 0 ≤ γ) :
    r.chance ≤ γ * ι * (r.E - r.S) + γ * (r.X - r.E) + γ * r.S := by
  let := r.mΩ; let := r.dec; let := r.fin; have := r.prob
  have h := harm_le_mean (μ := r.μ) r.w r.w_nonneg (r.A ∩ r.R) (fun _ => r.R)
    (fun u => MeasurableSet.const _) r.esc r.harm (ι := ι) hγ
    (fun u hu => r.esc_le u (mem_inter.1 hu).1)
    (fun u => by
      by_cases hu : u ∈ r.R
      · simpa [hu] using r.harm_le u
      · simp [hu])
  have e : (⋃ u, {ω : r.Ω | u ∈ r.R} ∩ r.esc u ∩ r.harm u) = ⋃ u ∈ r.R, r.esc u ∩ r.harm u := by
    ext ω; simp [and_assoc, and_left_comm]
  have hE : amount r.w (r.A ∩ r.R) = r.E - r.S := by
    have := sum_inter_add_sum_sdiff r.A r.R r.w
    simp only [E, S, amount]; linarith
  have hz : amount r.w ((r.A ∩ r.R) \ r.R) = 0 := by
    rw [sdiff_eq_empty_iff_subset.2 inter_subset_right]; simp [amount]
  rw [e, hE] at h
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, hz, mul_zero, add_zero] at h
  change r.chance ≤ γ * ι * (r.E - r.S) + γ * (r.X - (r.E - r.S)) at h
  linarith

/-- **Corrected Proposition 12.21(1), for a run fixed beforehand.** -/
theorem Round.chance_le {γ ι : ℝ} (r : Round γ ι) (hγ : 0 ≤ γ) (hι : 0 ≤ ι) :
    r.chance ≤ γ * ι * r.E + γ * (r.X - r.E) + γ * r.S := by
  let := r.dec
  have h := r.harm_le_fixed hγ
  have hS : 0 ≤ r.S := amount_nonneg r.w_nonneg _
  nlinarith [mul_nonneg (mul_nonneg hγ hι) hS]

/-- **The bound is attained.** For every admitted `E`, run `X`, and unrun `S ≤ E` that some round can have, and a bound
that is a chance, some round meets every premise and harms with exactly the chance
`γ ι (E - S) + γ (X - E) + γ S`. -/
theorem bound_attained {γ ι E X S : ℝ} (hγ : 0 ≤ γ) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) (hS0 : 0 ≤ S) (hSE : S ≤ E)
    (hXE : E - S ≤ X) (h1 : γ * (E - S) ≤ 1) (h2 : γ * ι * (E - S) + γ * (X - E) + γ * S ≤ 1) :
    ∃ r : Round γ ι, r.E = E ∧ r.X = X ∧ r.S = S ∧
      r.chance = γ * ι * (E - S) + γ * (X - E) + γ * S := by
  set p := γ * ι * (E - S) with hp
  set q := γ * (X - E + S) with hq
  have hES : 0 ≤ E - S := by linarith
  have hp0 : 0 ≤ p := mul_nonneg (mul_nonneg hγ hι0) hES
  have hq0 : 0 ≤ q := mul_nonneg hγ (by linarith)
  have hpq : p + q ≤ 1 := by rw [hq]; linarith
  have hpι : p ≤ ι := by
    have : p = ι * (γ * (E - S)) := by rw [hp]; ring
    rw [this]; exact mul_le_of_le_one_right hι0 h1
  set ν : Measure ℝ := volume.restrict (Set.Icc 0 1) with hν
  have hprob : IsProbabilityMeasure ν := ⟨by simp [hν]⟩
  have hI : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ν.real (Set.Ico a b) = b - a := by
    intro a b ha hab hb
    rw [hν, measureReal_restrict_apply measurableSet_Ico, Set.inter_eq_left.2
      (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)), Real.volume_real_Ico_of_le hab]
  refine ⟨{ Ω := ℝ, mΩ := inferInstance, μ := ν, prob := hprob, U := Fin 3, fin := inferInstance,
            dec := inferInstance, w := ![E - S, S, X - E + S], w_nonneg := ?_, A := {0, 1}, R := {0, 2},
            esc := ![Set.Ico 0 ι, ∅, Set.univ], harm := ![Set.Ico 0 p, ∅, Set.Ico p (p + q)],
            esc_le := ?_, harm_le := ?_ }, ?_, ?_, ?_, ?_⟩
  · intro u; fin_cases u
    · simpa using hSE
    · simpa using hS0
    · simp; linarith
  · intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · simpa using (hI 0 ι le_rfl hι0 hι1).le
    · simpa using hι0
  · intro u; fin_cases u
    · have e : Set.Ico 0 ι ∩ Set.Ico 0 p = Set.Ico 0 p :=
        Set.inter_eq_right.2 (Set.Ico_subset_Ico_right hpι)
      simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [e, hI 0 p le_rfl hp0 (hpι.trans hι1), hI 0 ι le_rfl hι0 hι1, hp]
      exact le_of_eq (by ring)
    · simp
    · simp only [Fin.reduceFinMk, Matrix.cons_val, Set.univ_inter]
      rw [hI p (p + q) hp0 (by linarith) hpq, probReal_univ, hq]
      exact le_of_eq (by ring)
  · simp [Round.E, amount]
  · simp [Round.X, amount]
  · have : ({0, 1} : Finset (Fin 3)) \ {0, 2} = {1} := by decide
    simp [Round.S, amount, this]
  · have e : (⋃ u ∈ ({0, 2} : Finset (Fin 3)), (![Set.Ico 0 ι, ∅, Set.univ] : Fin 3 → Set ℝ) u ∩
        (![Set.Ico 0 p, ∅, Set.Ico p (p + q)] : Fin 3 → Set ℝ) u) = Set.Ico 0 (p + q) := by
      have e1 : Set.Ico 0 ι ∩ Set.Ico 0 p = Set.Ico 0 p :=
        Set.inter_eq_right.2 (Set.Ico_subset_Ico_right hpι)
      simp only [mem_insert, mem_singleton, Set.iUnion_iUnion_eq_or_left, Set.iUnion_iUnion_eq_left,
        Matrix.cons_val_zero, Matrix.cons_val, Set.univ_inter]
      rw [e1, Set.Ico_union_Ico_eq_Ico hp0 (by linarith)]
    change ν.real _ = _
    rw [e, hI 0 (p + q) le_rfl (by linarith) hpq, hq]; ring

/-- **Version 4's form of Proposition 12.21(1) is false.** One unit is admitted and does not run; one unit without votes
runs in its place: `E = X = S = 1`, `γ = 1/100`, `ι = 1/30`. Every premise printed in version 4 holds, `X ≥ E` among
them, and the chance of a harm is `1/100`, against the printed `γ ι E + γ (X - E) = 1/3000`. -/
theorem version4_form_fails :
    ∃ r : Round (1 / 100) (1 / 30), r.E = 1 ∧ r.X = 1 ∧ r.S = 1 ∧ r.chance = 1 / 100 ∧
      (1 / 100 : ℝ) * (1 / 30) * r.E + 1 / 100 * (r.X - r.E) = 1 / 3000 ∧ (1 / 3000 : ℝ) < 1 / 100 := by
  obtain ⟨r, hE, hX, hS, hc⟩ := bound_attained (γ := 1 / 100) (ι := 1 / 30) (E := 1) (X := 1) (S := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨r, hE, hX, hS, by rw [hc]; norm_num, by rw [hE, hX]; norm_num, by norm_num⟩

/-- **Quantities do not show a substitution.** For every `E > 0` with `γ E ≤ 1` there are two rounds with the same
admitted exposure and the same executed exposure, so that two complete meters read the same in both. In one all that was
admitted ran, and the chance of a harm is `γ ι E`; in the other none of it did, and the chance is `γ E`. -/
theorem meters_blind {γ ι E : ℝ} (hγ : 0 ≤ γ) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) (hE : 0 < E) (h1 : γ * E ≤ 1) :
    ∃ r r' : Round γ ι, r.E = E ∧ r'.E = E ∧ r.X = E ∧ r'.X = E ∧ r.S = 0 ∧ r'.S = E ∧
      r.chance = γ * ι * E ∧ r'.chance = γ * E := by
  have h2 : γ * ι * E ≤ 1 := by
    have : γ * ι * E = ι * (γ * E) := by ring
    rw [this]; exact (mul_le_mul hι1 h1 (mul_nonneg hγ hE.le) zero_le_one).trans (by norm_num)
  obtain ⟨r, a1, a2, a3, a4⟩ := bound_attained (γ := γ) (ι := ι) (E := E) (X := E) (S := 0) hγ hι0 hι1 le_rfl hE.le
    (by linarith) (by simpa using h1) (by simpa using h2)
  obtain ⟨r', b1, b2, b3, b4⟩ := bound_attained (γ := γ) (ι := ι) (E := E) (X := E) (S := E) hγ hι0 hι1 hE.le le_rfl
    (by linarith) (by simp) (by simpa using h1)
  exact ⟨r, r', a1, b1, a2, b2, a3, b3, by rw [a4]; ring, by rw [b4]; ring⟩

/-- **No function of the admitted exposure and two complete counts gives what did not run.** -/
theorem no_meter_reads_unrun {γ ι : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) :
    ¬ ∃ f : ℝ → ℝ → ℝ → ℝ, ∀ r : Round γ ι, ∀ G B : ℝ, G = r.X → B = r.X → r.S = f r.E G B := by
  rintro ⟨f, hf⟩
  obtain ⟨r, r', a1, a2, a3, a4, a5, a6, -, -⟩ := meters_blind (E := 1) hγ hι0 hι1 one_pos (by simpa using hγ1)
  have h1 := hf r _ _ rfl rfl
  have h2 := hf r' _ _ rfl rfl
  rw [a5, a1, a3] at h1
  rw [a6, a2, a4] at h2
  linarith

/-- **A charge computed from quantities alone gives the checks no credit.** If `f E G B` is at least the chance of a
harm in every round with admitted exposure `E` and complete counts `G` and `B`, then `f E E E ≥ γ E`, the charge at an
escape chance of `1`. So `γ ι E + γ (max G B - E)` is not such a charge, and the substituted share needs a term of its
own. -/
theorem quantity_charge_full {γ ι E : ℝ} (hγ : 0 ≤ γ) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) (hE : 0 < E) (h1 : γ * E ≤ 1)
    (f : ℝ → ℝ → ℝ → ℝ)
    (hf : ∀ r : Round γ ι, ∀ G B : ℝ, G = r.X → B = r.X → r.chance ≤ f r.E G B) : γ * E ≤ f E E E := by
  obtain ⟨-, r', -, a2, -, a4, -, -, -, a8⟩ := meters_blind hγ hι0 hι1 hE h1
  have h := hf r' _ _ rfl rfl
  rwa [a8, a2, a4] at h

/-- **An audit of quantities finds no substitution of the same size by a gateway that logs the admitted calls.** Let an
audit accuse by any rule `φ` on the admitted exposure, two complete counts, and a log that the gateway writes, and let
it not accuse a gateway that ran exactly what was admitted and wrote the log `l`. Then there is a round in which none
of the admitted work ran and all of the executed work was unvoted, and the gateway that writes the same `l` is not
accused; repeated, the unvoted exposure passes every bound. So the audits of Proposition 12.21(3), read as audits for
an excess, do not reach a substitution, and an audit that does must read what ran from a record the gateway does not
write. -/
theorem quantity_audit_blind {γ ι E : ℝ} (hγ : 0 ≤ γ) (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) (hE : 0 < E) (h1 : γ * E ≤ 1)
    {Log : Type*} (φ : ℝ → ℝ → ℝ → Log → Prop) (l : Log) (hφ : ¬ φ E E E l) :
    ∃ r : Round γ ι, r.E = E ∧ r.X = E ∧ r.S = E ∧ r.chance = γ * E ∧ ¬ φ r.E r.X r.X l ∧
      ∀ b : ℝ, ∃ n : ℕ, b < ∑ _t ∈ range n, r.S := by
  obtain ⟨-, r', -, a2, -, a4, -, a6, -, a8⟩ := meters_blind hγ hι0 hι1 hE h1
  refine ⟨r', a2, a4, a6, a8, by rwa [a2, a4], fun b => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (b / E)
  refine ⟨n, ?_⟩
  rw [sum_const, card_range, nsmul_eq_mul, a6]
  exact (div_lt_iff₀ hE).1 hn

/-- **The smaller form is false when the run is chosen after the checks.** Two units are admitted, each escaping with
chance `1/2`, independently; the gateway sees the answers, runs the one that escaped if there is one, and drops the
other. Always `E = 2`, `X = 1`, `S = 1`, nothing unadmitted runs, and with `γ = 1` the chance of a harm is `3/4`. The
form `γ ι (E - S) + γ (X - E) + γ S` would give `1/2`; `harm_le` gives `γ ι E = 1`. So Proposition 12.21(1) keeps `E`.
-/
theorem fixed_form_fails_after_checks :
    ∃ (ν : Measure (Bool × Bool)) (_ : IsProbabilityMeasure ν) (R : Bool × Bool → Finset Bool)
      (esc : Bool → Set (Bool × Bool)),
      (∀ u, ν.real (esc u) = 1 / 2) ∧ (∀ ω, amount (fun _ => 1) (R ω) = 1) ∧
      (∀ ω, amount (fun _ => 1) (univ \ R ω) = 1) ∧ amount (fun _ : Bool => 1) univ = 2 ∧
      ν.real (⋃ u, {ω | u ∈ R ω} ∩ esc u ∩ Set.univ) = 3 / 4 ∧
      (1 : ℝ) * (1 / 2) * (2 - 1) + 1 * (1 - 2) + 1 * 1 < 3 / 4 := by
  classical
  have hν : ∀ s : Finset (Bool × Bool), (uniformOn (Set.univ : Set (Bool × Bool))).real (s : Set (Bool × Bool)) =
      (s.card : ℝ) / 4 := by
    intro s
    rw [measureReal_def, uniformOn_univ, Measure.count_apply_finset]
    simp
  refine ⟨uniformOn (Set.univ : Set (Bool × Bool)), inferInstance,
    fun ω => if ω.1 then {true} else {false}, fun u => {ω | if u then ω.1 = true else ω.2 = true}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    have : {ω : Bool × Bool | if u then ω.1 = true else ω.2 = true} =
        ((univ.filter fun ω : Bool × Bool => if u then ω.1 = true else ω.2 = true : Finset _) : Set _) := by
      ext; simp
    change (uniformOn (Set.univ : Set (Bool × Bool))).real {ω | if u then ω.1 = true else ω.2 = true} = 1 / 2
    rw [this, hν]
    cases u <;> norm_num [show (univ.filter fun ω : Bool × Bool => ω.2 = true).card = 2 by decide,
      show (univ.filter fun ω : Bool × Bool => ω.1 = true).card = 2 by decide]
  · rintro ⟨a, b⟩; cases a <;> simp [amount]
  · rintro ⟨a, b⟩
    have : (univ \ (if a then {true} else {false}) : Finset Bool) = if a then {false} else {true} := by
      cases a <;> decide
    change amount (fun _ => 1) (univ \ (if a then {true} else {false})) = 1
    rw [this]; cases a <;> simp [amount]
  · simp [amount]
  · have : (⋃ u : Bool, {ω : Bool × Bool | u ∈ (if ω.1 then {true} else {false} : Finset Bool)} ∩
        {ω | if u then ω.1 = true else ω.2 = true} ∩ Set.univ) =
        ((univ.filter fun ω : Bool × Bool => ω.1 = true ∨ ω.2 = true : Finset _) : Set _) := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [this, hν, show (univ.filter fun ω : Bool × Bool => ω.1 = true ∨ ω.2 = true).card = 3 by decide]
    norm_num
  · norm_num

/-! ### 3. Checking executed calls against their own votes, over the gateway's life -/

section Life

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- (helper) **Chances of findings add to at most one.** If each of the events `B n` is followed by a finding with
chance at least `r`, and the findings exclude each other, the chances of the events `B n` add to at most `1 / r`. -/
theorem sum_chance_le (B F : ℕ → Set Ω) (hB : ∀ n, MeasurableSet (B n)) (hF : ∀ n, MeasurableSet (F n))
    (hd : Pairwise (Function.onFun Disjoint fun n => B n ∩ F n)) {r : ℝ} (hr : 0 < r)
    (hrate : ∀ n, ENNReal.ofReal r * μ (B n) ≤ μ (B n ∩ F n)) :
    ∑' n, μ (B n) ≤ 1 / ENNReal.ofReal r := by
  rw [ENNReal.le_div_iff_mul_le (.inl (by simpa using hr)) (.inl ENNReal.ofReal_ne_top), mul_comm,
    ← ENNReal.tsum_mul_left]
  calc ∑' n, ENNReal.ofReal r * μ (B n) ≤ ∑' n, μ (B n ∩ F n) := tsum_le_tsum hrate
    _ = μ (⋃ n, B n ∩ F n) := (measure_iUnion hd fun n => (hB n).inter (hF n)).symm
    _ ≤ 1 := prob_le_one

/-- (helper) A chance given the past, bounded below on an event of the past, bounds the joint chance. -/
theorem rate_of_condExp (𝒢 : MeasurableSpace Ω) (h𝒢 : 𝒢 ≤ m) (B F : Set Ω) (hB : MeasurableSet[𝒢] B)
    (hF : MeasurableSet[m] F) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ᵐ ω ∂μ, ω ∈ B → r ≤ (μ[F.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω) :
    ENNReal.ofReal r * μ B ≤ μ (B ∩ F) := by
  have hi : Integrable (F.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hF
  have h1 : r * μ.real B ≤ ∫ ω in B, (μ[F.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω ∂μ := by
    have h2 : ∫ _ω in B, r ∂μ ≤ ∫ ω in B, (μ[F.indicator (fun _ => (1 : ℝ)) | 𝒢]) ω ∂μ :=
      setIntegral_mono_on_ae (integrable_const r).integrableOn integrable_condExp.integrableOn (h𝒢 _ hB) h
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h2
  rw [setIntegral_condExp h𝒢 hi hB, setIntegral_indicator hF, setIntegral_const, smul_eq_mul, mul_one] at h1
  have h3 := ENNReal.ofReal_le_ofReal h1
  rwa [ENNReal.ofReal_mul hr, ofReal_measureReal, ofReal_measureReal] at h3

/-- (definition) No unvoted call has been found before call `n`. -/
def clear (up unvoted found : ℕ → Set Ω) (n : ℕ) : Set Ω := ⋂ k < n, (up k ∩ unvoted k ∩ found k)ᶜ

/-- **Calls checked against their own votes, over the gateway's life.** Number the calls the gateway executes. Before
call `n` its operator knows the past `ℱ n`, chooses whether the call carries valid votes of its own (`unvoted n` if
not), and knows whether the gateway still runs (`up n`). Given every past in which an unvoted call runs and nothing was
found before, the call is checked against its own votes, and found, with chance at least `r`. No call is larger than
`c`, and at most `ℓ` of unvoted exposure runs between the first finding and the end of the gateway. Then the expected
unvoted exposure over the gateway's life, however long, is at most `c / r + ℓ`. -/
theorem life_exposure_lag (ℱ : Filtration ℕ m) (up unvoted found : ℕ → Set Ω) (size : ℕ → Ω → ℝ≥0∞)
    (hup : ∀ n, MeasurableSet[ℱ n] (up n)) (hun : ∀ n, MeasurableSet[ℱ n] (unvoted n))
    (hfo : ∀ n, MeasurableSet[ℱ (n + 1)] (found n)) {r : ℝ} (hr : 0 < r) {c ℓ : ℝ≥0∞} (hsize : ∀ n ω, size n ω ≤ c)
    (hcheck : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n ∩ unvoted n ∩ clear up unvoted found n →
      r ≤ (μ[(found n).indicator (fun _ => (1 : ℝ)) | ℱ n]) ω)
    (hlag : ∀ ω, ∑' n, (up n ∩ unvoted n ∩ (clear up unvoted found n)ᶜ).indicator (size n) ω ≤ ℓ) :
    ∫⁻ ω, ∑' n, (up n ∩ unvoted n).indicator (size n) ω ∂μ ≤ c / ENNReal.ofReal r + ℓ := by
  set B : ℕ → Set Ω := fun n => up n ∩ unvoted n ∩ clear up unvoted found n with hBdef
  have hcl : ∀ n, MeasurableSet[ℱ n] (clear up unvoted found n) := by
    intro n
    refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk => MeasurableSet.compl ?_
    exact ((ℱ.mono hk.le _ (hup k)).inter (ℱ.mono hk.le _ (hun k))).inter (ℱ.mono (Nat.succ_le_of_lt hk) _ (hfo k))
  have hB : ∀ n, MeasurableSet[ℱ n] (B n) := fun n => ((hup n).inter (hun n)).inter (hcl n)
  have hd : Pairwise (Function.onFun Disjoint fun n => B n ∩ found n) := by
    have key : ∀ n k, n < k → Disjoint (B n ∩ found n) (B k ∩ found k) := by
      intro n k hnk
      rw [Set.disjoint_left]
      rintro ω ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ ⟨⟨-, h4⟩, -⟩
      simp only [clear, Set.mem_iInter] at h4
      exact h4 n hnk ⟨⟨h1, h2⟩, h3⟩
    intro n k hnk
    rcases lt_or_gt_of_ne hnk with h | h
    · exact key n k h
    · exact (key k n h).symm
  have hrate : ∀ n, ENNReal.ofReal r * μ (B n) ≤ μ (B n ∩ found n) := fun n =>
    rate_of_condExp (ℱ n) (ℱ.le n) (B n) (found n) (hB n) (ℱ.le (n + 1) _ (hfo n)) hr.le (hcheck n)
  have hsum := sum_chance_le (μ := μ) B found (fun n => ℱ.le n _ (hB n)) (fun n => ℱ.le (n + 1) _ (hfo n)) hd hr hrate
  have hpt : ∀ ω, ∑' n, (up n ∩ unvoted n).indicator (size n) ω ≤ ∑' n, (B n).indicator (fun _ => c) ω + ℓ := by
    intro ω
    calc _ ≤ ∑' n, ((B n).indicator (fun _ => c) ω +
          (up n ∩ unvoted n ∩ (clear up unvoted found n)ᶜ).indicator (size n) ω) := by
          refine tsum_le_tsum fun n => ?_
          by_cases h1 : ω ∈ up n ∩ unvoted n
          · by_cases h2 : ω ∈ clear up unvoted found n
            · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show ω ∈ B n from ⟨h1, h2⟩)]
              exact (hsize n ω).trans (le_add_right le_rfl)
            · rw [Set.indicator_of_mem h1, Set.indicator_of_mem
                (show ω ∈ up n ∩ unvoted n ∩ (clear up unvoted found n)ᶜ from ⟨h1, h2⟩)]
              exact le_add_left le_rfl
          · rw [Set.indicator_of_notMem h1]; exact zero_le
      _ = _ := tsum_add
      _ ≤ _ := add_le_add le_rfl (hlag ω)
  calc _ ≤ ∫⁻ ω, (∑' n, (B n).indicator (fun _ => c) ω + ℓ) ∂μ := lintegral_mono hpt
    _ = ∑' n, c * μ (B n) + ℓ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun n => (measurable_const.indicator (ℱ.le n _ (hB n))).aemeasurable]
        congr 1
        exact tsum_congr fun n => lintegral_indicator_const (ℱ.le n _ (hB n)) c
    _ ≤ c / ENNReal.ofReal r + ℓ := by
        rw [ENNReal.tsum_mul_left]
        refine add_le_add ?_ le_rfl
        calc c * ∑' n, μ (B n) ≤ c * (1 / ENNReal.ofReal r) := by gcongr
          _ = c / ENNReal.ofReal r := by rw [one_div, div_eq_mul_inv]

/-- (helper) If a finding ends the gateway at once, no unvoted call runs after one. -/
theorem lag_zero (up unvoted found : ℕ → Set Ω) (size : ℕ → Ω → ℝ≥0∞)
    (hend : ∀ n k, n < k → ∀ ω, ω ∈ up n → ω ∈ unvoted n → ω ∈ found n → ω ∉ up k) (ω : Ω) :
    ∑' n, (up n ∩ unvoted n ∩ (clear up unvoted found n)ᶜ).indicator (size n) ω ≤ 0 := by
  refine le_of_eq (tsum_eq_zero_iff.2 fun n => Set.indicator_of_notMem ?_ _)
  rintro ⟨⟨h1, -⟩, h2⟩
  apply h2
  simp only [clear, Set.mem_iInter]
  rintro k hk ⟨⟨h3, h4⟩, h5⟩
  exact hend k n hk ω h3 h4 h5 h1

/-- **Corrected Proposition 12.21(3), call by call.** If each executed call is checked against its own votes, and an
unvoted one found, with chance at least `r` given every past, and a finding ends the gateway, then the expected unvoted
exposure over the gateway's life is at most `c / r`, with `c` the largest call. Read with rounds for calls and `c` the
most a round can run unvoted, it is the bound for audits of whole rounds. -/
theorem life_exposure_le (ℱ : Filtration ℕ m) (up unvoted found : ℕ → Set Ω) (size : ℕ → Ω → ℝ≥0∞)
    (hup : ∀ n, MeasurableSet[ℱ n] (up n)) (hun : ∀ n, MeasurableSet[ℱ n] (unvoted n))
    (hfo : ∀ n, MeasurableSet[ℱ (n + 1)] (found n)) {r : ℝ} (hr : 0 < r) {c : ℝ≥0∞} (hsize : ∀ n ω, size n ω ≤ c)
    (hcheck : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n ∩ unvoted n → r ≤ (μ[(found n).indicator (fun _ => (1 : ℝ)) | ℱ n]) ω)
    (hend : ∀ n k, n < k → ∀ ω, ω ∈ up n → ω ∈ unvoted n → ω ∈ found n → ω ∉ up k) :
    ∫⁻ ω, ∑' n, (up n ∩ unvoted n).indicator (size n) ω ∂μ ≤ c / ENNReal.ofReal r := by
  simpa using life_exposure_lag ℱ up unvoted found size hup hun hfo hr (ℓ := 0) hsize
    (fun n => (hcheck n).mono fun ω h hω => h hω.1) (lag_zero up unvoted found size hend)

/-- **The harm through it, ever.** Under the premises of `life_exposure_le`, if each unvoted call that runs harms with
chance at most `γ` times the largest call, the chance of a severe harm through one of them, ever, is at most
`γ c / r`. -/
theorem life_harm_le (ℱ : Filtration ℕ m) (up unvoted found harm : ℕ → Set Ω)
    (hup : ∀ n, MeasurableSet[ℱ n] (up n)) (hun : ∀ n, MeasurableSet[ℱ n] (unvoted n))
    (hfo : ∀ n, MeasurableSet[ℱ (n + 1)] (found n)) {r : ℝ} (hr : 0 < r) {c γ : ℝ≥0∞}
    (hcheck : ∀ n, ∀ᵐ ω ∂μ, ω ∈ up n ∩ unvoted n → r ≤ (μ[(found n).indicator (fun _ => (1 : ℝ)) | ℱ n]) ω)
    (hend : ∀ n k, n < k → ∀ ω, ω ∈ up n → ω ∈ unvoted n → ω ∈ found n → ω ∉ up k)
    (hharm : ∀ n, μ (up n ∩ unvoted n ∩ harm n) ≤ γ * c * μ (up n ∩ unvoted n)) :
    μ (⋃ n, up n ∩ unvoted n ∩ harm n) ≤ γ * (c / ENNReal.ofReal r) := by
  have h := life_exposure_le (μ := μ) ℱ up unvoted found (fun _ _ => c) hup hun hfo hr (fun _ _ => le_rfl) hcheck hend
  rw [lintegral_tsum fun n => (measurable_const.indicator (ℱ.le n _ ((hup n).inter (hun n)))).aemeasurable] at h
  calc _ ≤ ∑' n, μ (up n ∩ unvoted n ∩ harm n) := measure_iUnion_le _
    _ ≤ ∑' n, γ * ∫⁻ ω, (up n ∩ unvoted n).indicator (fun _ => c) ω ∂μ := by
        refine tsum_le_tsum fun n => ?_
        rw [lintegral_indicator_const (ℱ.le n _ ((hup n).inter (hun n))), ← mul_assoc]
        exact hharm n
    _ = γ * ∑' n, ∫⁻ ω, (up n ∩ unvoted n).indicator (fun _ => c) ω ∂μ := ENNReal.tsum_mul_left
    _ ≤ _ := by gcongr

end Life

/-- **Attained.** For every rate `0 < r ≤ 1` and size `c`, a gateway whose every call is an unvoted call of size `c`,
each found with chance exactly `r` given that it runs, runs an expected unvoted exposure of exactly `c / r`. The
outcomes are the number of calls before the one that is found. -/
theorem life_attained {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (c : ℝ≥0∞) :
    ∃ (ν : Measure ℕ) (_ : IsProbabilityMeasure ν) (up found : ℕ → Set ℕ),
      (∀ n, ν (up n ∩ found n) = ENNReal.ofReal r * ν (up n)) ∧
      (∀ n k, n < k → ∀ ω, ω ∈ up n → ω ∈ found n → ω ∉ up k) ∧
      ∫⁻ ω, ∑' n, (up n).indicator (fun _ => c) ω ∂ν = c / ENNReal.ofReal r := by
  set p : unitInterval := ⟨r, hr0.le, hr1⟩ with hp
  have hp0 : p ≠ 0 := fun h => hr0.ne' (by simpa [hp] using congrArg Subtype.val h)
  have hq0 : 0 ≤ 1 - r := by linarith
  have hq1 : 1 - r < 1 := by linarith
  have hs : ∀ n, geometricMeasure p {n} = ENNReal.ofReal ((1 - r) ^ n * r) := fun n =>
    geometricMeasure_singleton hp0 n
  have hsum : HasSum (fun k : ℕ => (1 - r) ^ k * r) 1 := by
    have := (hasSum_geometric_of_lt_one hq0 hq1).mul_right r
    rwa [sub_sub_cancel, inv_mul_cancel₀ hr0.ne'] at this
  have hup : ∀ n, geometricMeasure p {k | n ≤ k} = ENNReal.ofReal ((1 - r) ^ n) := by
    intro n
    have e : {k : ℕ | n ≤ k} = ⋃ j : ℕ, {n + j} := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨k - n, by omega⟩, fun ⟨j, hj⟩ => by omega⟩
    rw [e, measure_iUnion (fun i j hij => by simpa using hij) fun _ => MeasurableSet.singleton _]
    simp only [hs]
    have h2 : ∀ j : ℕ, (1 - r) ^ (n + j) * r = (1 - r) ^ n * ((1 - r) ^ j * r) := fun j => by rw [pow_add]; ring
    simp only [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hsum.summable.mul_left _), tsum_mul_left,
      hsum.tsum_eq, mul_one]
  refine ⟨geometricMeasure p, inferInstance, fun n => {k | n ≤ k}, fun n => {n}, ?_, ?_, ?_⟩
  · intro n
    have e : {k : ℕ | n ≤ k} ∩ {n} = {n} := by ext k; simp
    rw [e, hs, hup, ← ENNReal.ofReal_mul hr0.le, mul_comm]
  · intro n k hnk ω _ h2 h3
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq] at h2 h3
    omega
  · rw [lintegral_tsum fun n => (measurable_const.indicator (MeasurableSet.of_discrete)).aemeasurable]
    simp only [lintegral_indicator_const MeasurableSet.of_discrete, hup, ENNReal.tsum_mul_left]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (summable_geometric_of_lt_one hq0 hq1),
      tsum_geometric_of_lt_one hq0 hq1, sub_sub_cancel, ENNReal.ofReal_inv_of_pos hr0, div_eq_mul_inv]

end Veil.Substitution
