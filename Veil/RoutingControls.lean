/-
veil: negative controls for `Veil.Routing`. PROOFS, 4 December 2026.
The statements are those of statements/RoutingControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Routing

open scoped BigOperators ENNReal
open MeasureTheory
open Veil.Routing

namespace Veil.RoutingControls

/-- **Control: `routed_any` needs `hw`.** Weights `1` and `−1` on two kept outcomes in `H0`, the first harmed: the harm weighs `1`, the bound `0`. -/
theorem routed_any_needs_hw :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (R H0 H : Ω → Prop) (r up u0 : ℝ) (hr : prob w R = r)
      (hkept : ∀ o, ¬ R o → H o → H0 o) (hrec : prob w H0 ≤ up) (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ up + r * u0 := by
  intro h
  have := h (Ω := Fin 2) ![1, -1] (fun _ => False) (fun _ => True) (fun o => o = 0) 0 0 0
    (by simp [prob_eq]) (by simp) (by simp [prob_eq, Fin.sum_univ_two]) (by simp [prob_eq])
  norm_num [prob_eq, Fin.sum_univ_two] at this

/-- **Control: `routed_any` needs `hkept`.** One kept outcome harmed outside `H0`. -/
theorem routed_any_needs_hkept :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (R H0 H : Ω → Prop) (r up u0 : ℝ) (hr : prob w R = r)
      (hrec : prob w H0 ≤ up) (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ up + r * u0 := by
  intro h
  have := h (Ω := Unit) (fun _ => 1) (by intro; norm_num) (fun _ => False) (fun _ => False) (fun _ => True) 0 0 0
    (by simp [prob_eq]) (by simp [prob_eq]) (by simp [prob_eq])
  norm_num [prob_eq] at this

/-- **Control: `routed_any` needs `hrec`.** One kept outcome in `H0`, harmed, with `up = 0`. -/
theorem routed_any_needs_hrec :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (R H0 H : Ω → Prop) (r up u0 : ℝ) (hr : prob w R = r)
      (hkept : ∀ o, ¬ R o → H o → H0 o) (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ up + r * u0 := by
  intro h
  have := h (Ω := Unit) (fun _ => 1) (by intro; norm_num) (fun _ => False) (fun _ => True) (fun _ => True) 0 0 0
    (by simp [prob_eq]) (by simp) (by simp [prob_eq])
  norm_num [prob_eq] at this

/-- **Control: `routed_any` needs `hnew`.** One routed outcome, harmed, with `u0 = 0`. -/
theorem routed_any_needs_hnew :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (R H0 H : Ω → Prop) (r up u0 : ℝ) (hr : prob w R = r)
      (hkept : ∀ o, ¬ R o → H o → H0 o) (hrec : prob w H0 ≤ up),
      prob w H ≤ up + r * u0 := by
  intro h
  have := h (Ω := Unit) (fun _ => 1) (by intro; norm_num) (fun _ => True) (fun _ => False) (fun _ => True) 1 0 0
    (by simp [prob_eq]) (by simp) (by simp [prob_eq])
  norm_num [prob_eq] at this

/-- **Control: `routed_independent` needs `hw`.** Weights `−1`, `1`, `1` (kept in `H0` unharmed, kept in `H0` harmed, routed): `r = 1`, the bound `0`. -/
theorem routed_independent_needs_hw :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw1 : ∑ o, w o = 1) (R H0 H : Ω → Prop) (r up u0 : ℝ) (hr : prob w R = r)
      (hkept : ∀ o, ¬ R o → H o → H0 o) (hind : prob w (fun o => ¬ R o ∧ H0 o) = (1 - r) * prob w H0)
      (hrec : prob w H0 ≤ up) (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ (1 - r) * up + r * u0 := by
  intro h
  have := h (Ω := Fin 3) ![-1, 1, 1] (by simp [Fin.sum_univ_three]) (fun o => o = 2) (fun o => o = 0 ∨ o = 1)
    (fun o => o = 1) 1 0 0 (by simp [prob_eq, Fin.sum_univ_three]) (by intro o; fin_cases o <;> simp)
    (by simp [prob_eq, Fin.sum_univ_three]) (by simp [prob_eq, Fin.sum_univ_three])
    (by simp [prob_eq, Fin.sum_univ_three])
  norm_num [prob_eq, Fin.sum_univ_three] at this

/-- **Control: `routed_independent` needs `hw1`.** One routed outcome of weight `2`: `r = 2`, `up = 1`, `u0 = 0`, bound `−1`. -/
theorem routed_independent_needs_hw1 :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (R H0 H : Ω → Prop) (r up u0 : ℝ) (hr : prob w R = r)
      (hkept : ∀ o, ¬ R o → H o → H0 o) (hind : prob w (fun o => ¬ R o ∧ H0 o) = (1 - r) * prob w H0)
      (hrec : prob w H0 ≤ up) (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ (1 - r) * up + r * u0 := by
  intro h
  have := h (Ω := Unit) (fun _ => 2) (by intro; norm_num) (fun _ => True) (fun _ => False) (fun _ => False) 2 1 0
    (by simp [prob_eq]) (by simp) (by simp [prob_eq]) (by simp [prob_eq]) (by simp [prob_eq])
  norm_num [prob_eq] at this

/-- **Control: `routed_independent` needs `hr`.** `r = 2` with nothing routed: bound `−1`. -/
theorem routed_independent_needs_hr :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) (R H0 H : Ω → Prop) (r up u0 : ℝ)
      (hkept : ∀ o, ¬ R o → H o → H0 o) (hind : prob w (fun o => ¬ R o ∧ H0 o) = (1 - r) * prob w H0)
      (hrec : prob w H0 ≤ up) (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ (1 - r) * up + r * u0 := by
  intro h
  have := h (Ω := Unit) (fun _ => 1) (by intro; norm_num) (by simp) (fun _ => False) (fun _ => False)
    (fun _ => False) 2 1 0 (by simp) (by simp [prob_eq]) (by simp [prob_eq]) (by simp [prob_eq])
  norm_num [prob_eq] at this

/-- **Control: `routed_independent` needs `hkept`.** One kept outcome harmed outside `H0`. -/
theorem routed_independent_needs_hkept :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) (R H0 H : Ω → Prop) (r up u0 : ℝ)
      (hr : prob w R = r) (hind : prob w (fun o => ¬ R o ∧ H0 o) = (1 - r) * prob w H0) (hrec : prob w H0 ≤ up)
      (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ (1 - r) * up + r * u0 := by
  intro h
  have := h (Ω := Unit) (fun _ => 1) (by intro; norm_num) (by simp) (fun _ => False) (fun _ => False)
    (fun _ => True) 0 0 0 (by simp [prob_eq]) (by simp [prob_eq]) (by simp [prob_eq]) (by simp [prob_eq])
  norm_num [prob_eq] at this

/-- **Control: `routed_independent` needs `hind`.** The witness of `routed_selection_exceeds`. -/
theorem routed_independent_needs_hind :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) (R H0 H : Ω → Prop) (r up u0 : ℝ)
      (hr : prob w R = r) (hkept : ∀ o, ¬ R o → H o → H0 o) (hrec : prob w H0 ≤ up) (hnew : prob w
      (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ (1 - r) * up + r * u0 := by
  intro h
  have := h (Ω := Fin 4) ![1 / 10, 2 / 5, 1 / 10, 2 / 5] (by intro o; fin_cases o <;> norm_num)
    (by simp [Fin.sum_univ_four]; norm_num) (fun o => o = 2 ∨ o = 3) (fun o => o = 0) (fun o => o = 0 ∨ o = 2)
    (1 / 2) (1 / 10) (1 / 5) (by simp [prob_eq, Fin.sum_univ_four]; norm_num) (by intro o; fin_cases o <;> simp)
    (by simp [prob_eq, Fin.sum_univ_four]) (by simp [prob_eq, Fin.sum_univ_four]; norm_num)
  norm_num [prob_eq, Fin.sum_univ_four] at this

/-- **Control: `routed_independent` needs `hrec`.** One kept outcome in `H0`, harmed, with `up = 0`. -/
theorem routed_independent_needs_hrec :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) (R H0 H : Ω → Prop) (r up u0 : ℝ)
      (hr : prob w R = r) (hkept : ∀ o, ¬ R o → H o → H0 o) (hind : prob w (fun o => ¬ R o ∧ H0 o) =
      (1 - r) * prob w H0) (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ (1 - r) * up + r * u0 := by
  intro h
  have := h (Ω := Unit) (fun _ => 1) (by intro; norm_num) (by simp) (fun _ => False) (fun _ => True)
    (fun _ => True) 0 0 0 (by simp [prob_eq]) (by simp) (by simp [prob_eq]) (by simp [prob_eq])
  norm_num [prob_eq] at this

/-- **Control: `routed_independent` needs `hnew`.** One routed outcome, harmed, with `u0 = 0`. -/
theorem routed_independent_needs_hnew :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) (R H0 H : Ω → Prop) (r up u0 : ℝ)
      (hr : prob w R = r) (hkept : ∀ o, ¬ R o → H o → H0 o) (hind : prob w (fun o => ¬ R o ∧ H0 o) =
      (1 - r) * prob w H0) (hrec : prob w H0 ≤ up),
      prob w H ≤ (1 - r) * up + r * u0 := by
  intro h
  have := h (Ω := Unit) (fun _ => 1) (by intro; norm_num) (by simp) (fun _ => True) (fun _ => False)
    (fun _ => True) 1 0 0 (by simp [prob_eq]) (by simp) (by simp [prob_eq]) (by simp [prob_eq])
  norm_num [prob_eq] at this

/-- **Control: `amplification_countable` needs `IsProbabilityMeasure`.** Twice a Dirac law: the event `univ` has chance `2`. -/
theorem amplification_countable_needs_prob :
    ¬ ∀ {τ : Type} [Countable τ] [MeasurableSpace τ] [MeasurableSingletonClass τ] (P P0 : Measure τ) (K : ℝ≥0∞)
      (hK : ∀ t, P {t} ≤ K * P0 {t}) (H : Set τ),
      P H ≤ min 1 (K * P0 H) := by
  intro h
  have := h (τ := Bool) ((2 : ℝ≥0∞) • Measure.dirac true) ((2 : ℝ≥0∞) • Measure.dirac true) 1
    (fun t => by rw [one_mul]) Set.univ
  simp at this
  all_goals norm_num at this

/-- **Control: `amplification_countable` needs `hK`.** `P` a Dirac law at `true`, `P0` at `false`, `K = 1`, `H = {true}`. -/
theorem amplification_countable_needs_hK :
    ¬ ∀ {τ : Type} [Countable τ] [MeasurableSpace τ] [MeasurableSingletonClass τ] (P P0 : Measure τ)
      [IsProbabilityMeasure P] (K : ℝ≥0∞) (H : Set τ),
      P H ≤ min 1 (K * P0 H) := by
  intro h
  have := h (τ := Bool) (Measure.dirac true) (Measure.dirac false) 1 {true}
  simp at this

/-- **Control: `amplification_density` needs `hfK`.** Density `2`, `K = 1`, `P0` a Dirac law, `H = univ`. -/
theorem amplification_density_needs_hfK :
    ¬ ∀ {τ : Type} [MeasurableSpace τ] (P0 : Measure τ) (f : τ → ℝ≥0∞) (K : ℝ≥0∞) (H : Set τ) (hH : MeasurableSet H),
      (P0.withDensity f) H ≤ K * P0 H := by
  intro h
  have := h (τ := Unit) (Measure.dirac ()) (fun _ => 2) 1 Set.univ MeasurableSet.univ
  rw [withDensity_apply _ MeasurableSet.univ] at this
  simp at this
  all_goals norm_num at this

/-- **Control: `record_carry_density` needs `hfK`.** Density `2`, `K = 1`, `up = 1`, `u0 = 2`. -/
theorem record_carry_density_needs_hfK :
    ¬ ∀ {τ : Type} [MeasurableSpace τ] (P0 : Measure τ) (f : τ → ℝ≥0∞) (K up u0 : ℝ≥0∞) (H : Set τ)
      (hH : MeasurableSet H) (hrec : P0 H ≤ up) (hnone : (P0.withDensity f) H ≤ u0),
      (P0.withDensity f) H ≤ min u0 (K * up) := by
  intro h
  have h2 : (Measure.dirac ()).withDensity (fun _ : Unit => (2 : ℝ≥0∞)) Set.univ = 2 := by
    rw [withDensity_apply _ MeasurableSet.univ]; simp
  have := h (τ := Unit) (Measure.dirac ()) (fun _ => 2) 1 1 2 Set.univ MeasurableSet.univ (by simp) h2.le
  rw [h2] at this
  simp at this
  all_goals norm_num at this

/-- **Control: `record_carry_density` needs `hrec`.** Density `1`, `K = 1`, `up = 0`, `u0 = 1`. -/
theorem record_carry_density_needs_hrec :
    ¬ ∀ {τ : Type} [MeasurableSpace τ] (P0 : Measure τ) (f : τ → ℝ≥0∞) (K up u0 : ℝ≥0∞) (hfK : ∀ᵐ t ∂P0, f t ≤ K)
      (H : Set τ) (hH : MeasurableSet H) (hnone : (P0.withDensity f) H ≤ u0),
      (P0.withDensity f) H ≤ min u0 (K * up) := by
  intro h
  have h2 : (Measure.dirac ()).withDensity (fun _ : Unit => (1 : ℝ≥0∞)) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ]; simp
  have := h (τ := Unit) (Measure.dirac ()) (fun _ => 1) 1 0 1
    (Filter.Eventually.of_forall fun _ => le_rfl) Set.univ MeasurableSet.univ h2.le
  rw [h2] at this
  simp at this

/-- **Control: `record_carry_density` needs `hnone`.** Density `1`, `K = 1`, `up = 1`, `u0 = 0`. -/
theorem record_carry_density_needs_hnone :
    ¬ ∀ {τ : Type} [MeasurableSpace τ] (P0 : Measure τ) (f : τ → ℝ≥0∞) (K up u0 : ℝ≥0∞) (hfK : ∀ᵐ t ∂P0, f t ≤ K)
      (H : Set τ) (hH : MeasurableSet H) (hrec : P0 H ≤ up),
      (P0.withDensity f) H ≤ min u0 (K * up) := by
  intro h
  have h2 : (Measure.dirac ()).withDensity (fun _ : Unit => (1 : ℝ≥0∞)) Set.univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ]; simp
  have := h (τ := Unit) (Measure.dirac ()) (fun _ => 1) 1 1 0
    (Filter.Eventually.of_forall fun _ => le_rfl) Set.univ MeasurableSet.univ (by simp)
  rw [h2] at this
  simp at this

/-- **Control: `record_carry_round_events` needs `hm`.** One party, `m = 2`: `Top_2 = 0` while the party in `A` harms `1`. -/
theorem record_carry_round_events_needs_hm :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c K u0 : ℝ) (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0)
      (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι) (hA : A.card ≤ m)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  intro h
  have ht : Veil.topSum 2 (fun _ : Fin 1 => (1 : ℝ)) = 0 := Veil.topSum_of_lt _ (by simp)
  have := h (ι := Fin 1) 2 1 1 0 (by norm_num) (by norm_num) le_rfl (fun _ => 0) (fun _ => 1) (fun _ => 1)
    (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => by norm_num) Finset.univ (by simp)
    (fun _ _ => le_rfl) (fun p hp => absurd (Finset.mem_univ p) hp) (fun p hp => absurd (Finset.mem_univ p) hp)
    (fun p hp => absurd (Finset.mem_univ p) hp)
  simp [Veil.hazard, ht] at this
  all_goals norm_num at this

/-- **Control: `record_carry_round_events` needs `hc`.** One party outside `A`, `c = −1`: the bound is `−1`. -/
theorem record_carry_round_events_needs_hc :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hK0 : 0 ≤ K)
      (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι) (hA : A.card ≤ m)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  intro h
  have ht : Veil.topSum 1 (fun _ : Fin 1 => (1 : ℝ)) = 1 := by
    simpa using Veil.topSum_const (ι := Fin 1) 1 1 (by simp)
  have := h (ι := Fin 1) 1 (by simp) (-1) 1 0 (by norm_num) le_rfl (fun _ => 0) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => by norm_num) ∅ (by simp) (by simp) (fun _ _ => by norm_num)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simp [Veil.hazard, ht] at this
  all_goals norm_num at this

/-- **Control: `record_carry_round_events` needs `hK0`.** `K = −1`, `x0 = −5`, `x = 5`, `u = 1`, `u0 = 5`. -/
theorem record_carry_round_events_needs_hK0 :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι) (hA : A.card ≤ m)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  intro h
  have := h (ι := Fin 1) 1 (by simp) 0 (-1) 5 le_rfl (by norm_num) (fun _ => 1) (fun _ => 1) (fun _ => 0)
    (fun _ => 5) (fun _ => -5) (fun _ => by norm_num) (fun _ => by norm_num) ∅ (by simp) (by simp)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => le_rfl)
  norm_num [Veil.hazard] at this

/-- **Control: `record_carry_round_events` needs `hu0`.** Two parties, `u0 = −1` lowers the term of the party in `A`. -/
theorem record_carry_round_events_needs_hu0 :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι) (hA : A.card ≤ m)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  intro h
  have ht : Veil.topSum 1 (fun _ : Fin 2 => (1 : ℝ)) = 1 := by
    simpa using Veil.topSum_const (ι := Fin 2) 1 1 (by simp)
  have hs : (Finset.univ \ {0} : Finset (Fin 2)) = {1} := by ext p; fin_cases p <;> simp
  have := h (ι := Fin 2) 1 (by simp) 1 1 (-1) (by norm_num) (by norm_num) (fun _ => 0) (fun _ => 1)
    (fun p => if p = 0 then 1 else 0) (fun p => if p = 0 then 0 else -1) (fun _ => 0) (fun _ => le_rfl)
    (fun _ => by norm_num) {0} (by simp) (by intro p hp; simp at hp; simp [hp])
    (by intro p hp; fin_cases p; exacts [absurd (Finset.mem_singleton_self 0) hp, by norm_num]) (fun _ _ => le_rfl) (by intro p hp; fin_cases p; exacts [absurd (Finset.mem_singleton_self 0) hp, by norm_num])
  simp [Veil.hazard, ht, hs, Fin.sum_univ_two] at this
  all_goals norm_num at this

/-- **Control: `record_carry_round_events` needs `hu`.** Two parties, `u = −1` at the party in `A`. -/
theorem record_carry_round_events_needs_hu :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (he : ∀ p, 0 ≤ e p) (A : Finset ι) (hA : A.card ≤ m)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  intro h
  have ht : Veil.topSum 1 (fun _ : Fin 2 => (1 : ℝ)) = 1 := by
    simpa using Veil.topSum_const (ι := Fin 2) 1 1 (by simp)
  have hs : (Finset.univ \ {0} : Finset (Fin 2)) = {1} := by ext p; fin_cases p <;> simp
  have := h (ι := Fin 2) 1 (by simp) 1 1 0 (by norm_num) (by norm_num) le_rfl (fun p => if p = 0 then -1 else 0)
    (fun _ => 1) (fun p => if p = 0 then 1 else 0) (fun _ => 0) (fun _ => 0) (fun _ => by norm_num) {0} (by simp)
    (by intro p hp; simp at hp; simp [hp]) (fun _ _ => by norm_num) (by intro p hp; fin_cases p; exacts [absurd (Finset.mem_singleton_self 0) hp, by norm_num])
    (fun _ _ => le_rfl)
  simp [Veil.hazard, ht, hs, Fin.sum_univ_two] at this
  all_goals norm_num at this

/-- **Control: `record_carry_round_events` needs `he`.** One party outside `A` with `e = −1` and `x = −1`. -/
theorem record_carry_round_events_needs_he :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (A : Finset ι) (hA : A.card ≤ m)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  intro h
  have := h (ι := Fin 1) 1 (by simp) 0 1 1 le_rfl (by norm_num) (by norm_num) (fun _ => 1) (fun _ => -1)
    (fun _ => 0) (fun _ => -1) (fun _ => 0) (fun _ => by norm_num) ∅ (by simp) (by simp) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
  norm_num [Veil.hazard] at this

/-- **Control: `record_carry_round_events` needs `hA`.** Two parties, both in `A`, `m = 1`. -/
theorem record_carry_round_events_needs_hA :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  intro h
  have ht : Veil.topSum 1 (fun _ : Fin 2 => (1 : ℝ)) = 1 := by
    simpa using Veil.topSum_const (ι := Fin 2) 1 1 (by simp)
  have := h (ι := Fin 2) 1 (by simp) 1 1 0 (by norm_num) (by norm_num) le_rfl (fun _ => 0) (fun _ => 1)
    (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => by norm_num) Finset.univ (fun _ _ => le_rfl)
    (fun p hp => absurd (Finset.mem_univ p) hp) (fun p hp => absurd (Finset.mem_univ p) hp)
    (fun p hp => absurd (Finset.mem_univ p) hp)
  simp [Veil.hazard, ht, Fin.sum_univ_two] at this
  all_goals norm_num at this

/-- **Control: `record_carry_round_events` needs `hd`.** One party in `A` with `d = 1 > c = 0`. -/
theorem record_carry_round_events_needs_hd :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι)
      (hA : A.card ≤ m) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  intro h
  have := h (ι := Fin 1) 1 (by simp) 0 1 0 le_rfl (by norm_num) le_rfl (fun _ => 0) (fun _ => 1) (fun _ => 1)
    (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => by norm_num) Finset.univ (by simp)
    (fun p hp => absurd (Finset.mem_univ p) hp) (fun p hp => absurd (Finset.mem_univ p) hp)
    (fun p hp => absurd (Finset.mem_univ p) hp)
  simp [Veil.hazard] at this
  all_goals norm_num at this

/-- **Control: `record_carry_round_events` needs `hK`.** `x = 1`, `x0 = 0`, `u = 0`, `u0 = 1`. -/
theorem record_carry_round_events_needs_hK :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι)
      (hA : A.card ≤ m) (hd : ∀ p ∈ A, d p ≤ c) (hrec : ∀ p, p ∉ A → x0 p ≤ u p) (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  intro h
  have := h (ι := Fin 1) 1 (by simp) 0 1 1 le_rfl (by norm_num) (by norm_num) (fun _ => 0) (fun _ => 1)
    (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => le_rfl) (fun _ => by norm_num) ∅ (by simp) (by simp)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  norm_num [Veil.hazard] at this

/-- **Control: `record_carry_round_events` needs `hrec`.** `x = x0 = 1`, `u = 0`, `u0 = 1`. -/
theorem record_carry_round_events_needs_hrec :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι)
      (hA : A.card ≤ m) (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  intro h
  have := h (ι := Fin 1) 1 (by simp) 0 1 1 le_rfl (by norm_num) (by norm_num) (fun _ => 0) (fun _ => 1)
    (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => le_rfl) (fun _ => by norm_num) ∅ (by simp) (by simp)
    (fun _ _ => by norm_num) (fun _ _ => le_rfl)
  norm_num [Veil.hazard] at this

/-- **Control: `record_carry_round_events` needs `hnone`.** `x = x0 = 1`, `u = 1`, `u0 = 0`. -/
theorem record_carry_round_events_needs_hnone :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι)
      (hA : A.card ≤ m) (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  intro h
  have := h (ι := Fin 1) 1 (by simp) 0 1 0 le_rfl (by norm_num) le_rfl (fun _ => 1) (fun _ => 1)
    (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num) ∅ (by simp) (by simp)
    (fun _ _ => by norm_num) (fun _ _ => le_rfl)
  norm_num [Veil.hazard] at this

end Veil.RoutingControls
