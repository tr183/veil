/-
veil: negative controls for `Veil.Routing`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/RoutingControls.lean` repeats every statement word for word.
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
  sorry

/-- **Control: `routed_any` needs `hkept`.** One kept outcome harmed outside `H0`. -/
theorem routed_any_needs_hkept :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (R H0 H : Ω → Prop) (r up u0 : ℝ) (hr : prob w R = r)
      (hrec : prob w H0 ≤ up) (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ up + r * u0 := by
  sorry

/-- **Control: `routed_any` needs `hrec`.** One kept outcome in `H0`, harmed, with `up = 0`. -/
theorem routed_any_needs_hrec :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (R H0 H : Ω → Prop) (r up u0 : ℝ) (hr : prob w R = r)
      (hkept : ∀ o, ¬ R o → H o → H0 o) (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ up + r * u0 := by
  sorry

/-- **Control: `routed_any` needs `hnew`.** One routed outcome, harmed, with `u0 = 0`. -/
theorem routed_any_needs_hnew :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (R H0 H : Ω → Prop) (r up u0 : ℝ) (hr : prob w R = r)
      (hkept : ∀ o, ¬ R o → H o → H0 o) (hrec : prob w H0 ≤ up),
      prob w H ≤ up + r * u0 := by
  sorry

/-- **Control: `routed_independent` needs `hw`.** Weights `−1`, `1`, `1` (kept in `H0` unharmed, kept in `H0` harmed, routed): `r = 1`, the bound `0`. -/
theorem routed_independent_needs_hw :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw1 : ∑ o, w o = 1) (R H0 H : Ω → Prop) (r up u0 : ℝ) (hr : prob w R = r)
      (hkept : ∀ o, ¬ R o → H o → H0 o) (hind : prob w (fun o => ¬ R o ∧ H0 o) = (1 - r) * prob w H0)
      (hrec : prob w H0 ≤ up) (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ (1 - r) * up + r * u0 := by
  sorry

/-- **Control: `routed_independent` needs `hw1`.** One routed outcome of weight `2`: `r = 2`, `up = 1`, `u0 = 0`, bound `−1`. -/
theorem routed_independent_needs_hw1 :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (R H0 H : Ω → Prop) (r up u0 : ℝ) (hr : prob w R = r)
      (hkept : ∀ o, ¬ R o → H o → H0 o) (hind : prob w (fun o => ¬ R o ∧ H0 o) = (1 - r) * prob w H0)
      (hrec : prob w H0 ≤ up) (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ (1 - r) * up + r * u0 := by
  sorry

/-- **Control: `routed_independent` needs `hr`.** `r = 2` with nothing routed: bound `−1`. -/
theorem routed_independent_needs_hr :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) (R H0 H : Ω → Prop) (r up u0 : ℝ)
      (hkept : ∀ o, ¬ R o → H o → H0 o) (hind : prob w (fun o => ¬ R o ∧ H0 o) = (1 - r) * prob w H0)
      (hrec : prob w H0 ≤ up) (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ (1 - r) * up + r * u0 := by
  sorry

/-- **Control: `routed_independent` needs `hkept`.** One kept outcome harmed outside `H0`. -/
theorem routed_independent_needs_hkept :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) (R H0 H : Ω → Prop) (r up u0 : ℝ)
      (hr : prob w R = r) (hind : prob w (fun o => ¬ R o ∧ H0 o) = (1 - r) * prob w H0) (hrec : prob w H0 ≤ up)
      (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ (1 - r) * up + r * u0 := by
  sorry

/-- **Control: `routed_independent` needs `hind`.** The witness of `routed_selection_exceeds`. -/
theorem routed_independent_needs_hind :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) (R H0 H : Ω → Prop) (r up u0 : ℝ)
      (hr : prob w R = r) (hkept : ∀ o, ¬ R o → H o → H0 o) (hrec : prob w H0 ≤ up) (hnew : prob w
      (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ (1 - r) * up + r * u0 := by
  sorry

/-- **Control: `routed_independent` needs `hrec`.** One kept outcome in `H0`, harmed, with `up = 0`. -/
theorem routed_independent_needs_hrec :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) (R H0 H : Ω → Prop) (r up u0 : ℝ)
      (hr : prob w R = r) (hkept : ∀ o, ¬ R o → H o → H0 o) (hind : prob w (fun o => ¬ R o ∧ H0 o) =
      (1 - r) * prob w H0) (hnew : prob w (fun o => R o ∧ H o) ≤ u0 * r),
      prob w H ≤ (1 - r) * up + r * u0 := by
  sorry

/-- **Control: `routed_independent` needs `hnew`.** One routed outcome, harmed, with `u0 = 0`. -/
theorem routed_independent_needs_hnew :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hw1 : ∑ o, w o = 1) (R H0 H : Ω → Prop) (r up u0 : ℝ)
      (hr : prob w R = r) (hkept : ∀ o, ¬ R o → H o → H0 o) (hind : prob w (fun o => ¬ R o ∧ H0 o) =
      (1 - r) * prob w H0) (hrec : prob w H0 ≤ up),
      prob w H ≤ (1 - r) * up + r * u0 := by
  sorry

/-- **Control: `amplification_countable` needs `IsProbabilityMeasure`.** Twice a Dirac law: the event `univ` has chance `2`. -/
theorem amplification_countable_needs_prob :
    ¬ ∀ {τ : Type} [Countable τ] [MeasurableSpace τ] [MeasurableSingletonClass τ] (P P0 : Measure τ) (K : ℝ≥0∞)
      (hK : ∀ t, P {t} ≤ K * P0 {t}) (H : Set τ),
      P H ≤ min 1 (K * P0 H) := by
  sorry

/-- **Control: `amplification_countable` needs `hK`.** `P` a Dirac law at `true`, `P0` at `false`, `K = 1`, `H = {true}`. -/
theorem amplification_countable_needs_hK :
    ¬ ∀ {τ : Type} [Countable τ] [MeasurableSpace τ] [MeasurableSingletonClass τ] (P P0 : Measure τ)
      [IsProbabilityMeasure P] (K : ℝ≥0∞) (H : Set τ),
      P H ≤ min 1 (K * P0 H) := by
  sorry

/-- **Control: `amplification_density` needs `hfK`.** Density `2`, `K = 1`, `P0` a Dirac law, `H = univ`. -/
theorem amplification_density_needs_hfK :
    ¬ ∀ {τ : Type} [MeasurableSpace τ] (P0 : Measure τ) (f : τ → ℝ≥0∞) (K : ℝ≥0∞) (H : Set τ) (hH : MeasurableSet H),
      (P0.withDensity f) H ≤ K * P0 H := by
  sorry

/-- **Control: `record_carry_density` needs `hfK`.** Density `2`, `K = 1`, `up = 1`, `u0 = 2`. -/
theorem record_carry_density_needs_hfK :
    ¬ ∀ {τ : Type} [MeasurableSpace τ] (P0 : Measure τ) (f : τ → ℝ≥0∞) (K up u0 : ℝ≥0∞) (H : Set τ)
      (hH : MeasurableSet H) (hrec : P0 H ≤ up) (hnone : (P0.withDensity f) H ≤ u0),
      (P0.withDensity f) H ≤ min u0 (K * up) := by
  sorry

/-- **Control: `record_carry_density` needs `hrec`.** Density `1`, `K = 1`, `up = 0`, `u0 = 1`. -/
theorem record_carry_density_needs_hrec :
    ¬ ∀ {τ : Type} [MeasurableSpace τ] (P0 : Measure τ) (f : τ → ℝ≥0∞) (K up u0 : ℝ≥0∞) (hfK : ∀ᵐ t ∂P0, f t ≤ K)
      (H : Set τ) (hH : MeasurableSet H) (hnone : (P0.withDensity f) H ≤ u0),
      (P0.withDensity f) H ≤ min u0 (K * up) := by
  sorry

/-- **Control: `record_carry_density` needs `hnone`.** Density `1`, `K = 1`, `up = 1`, `u0 = 0`. -/
theorem record_carry_density_needs_hnone :
    ¬ ∀ {τ : Type} [MeasurableSpace τ] (P0 : Measure τ) (f : τ → ℝ≥0∞) (K up u0 : ℝ≥0∞) (hfK : ∀ᵐ t ∂P0, f t ≤ K)
      (H : Set τ) (hH : MeasurableSet H) (hrec : P0 H ≤ up),
      (P0.withDensity f) H ≤ min u0 (K * up) := by
  sorry

/-- **Control: `record_carry_round_events` needs `hm`.** One party, `m = 2`: `Top_2 = 0` while the party in `A` harms `1`. -/
theorem record_carry_round_events_needs_hm :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c K u0 : ℝ) (hc : 0 ≤ c) (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0)
      (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι) (hA : A.card ≤ m)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  sorry

/-- **Control: `record_carry_round_events` needs `hc`.** One party outside `A`, `c = −1`: the bound is `−1`. -/
theorem record_carry_round_events_needs_hc :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hK0 : 0 ≤ K)
      (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι) (hA : A.card ≤ m)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  sorry

/-- **Control: `record_carry_round_events` needs `hK0`.** `K = −1`, `x0 = −5`, `x = 5`, `u = 1`, `u0 = 5`. -/
theorem record_carry_round_events_needs_hK0 :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι) (hA : A.card ≤ m)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  sorry

/-- **Control: `record_carry_round_events` needs `hu0`.** Two parties, `u0 = −1` lowers the term of the party in `A`. -/
theorem record_carry_round_events_needs_hu0 :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι) (hA : A.card ≤ m)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  sorry

/-- **Control: `record_carry_round_events` needs `hu`.** Two parties, `u = −1` at the party in `A`. -/
theorem record_carry_round_events_needs_hu :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (he : ∀ p, 0 ≤ e p) (A : Finset ι) (hA : A.card ≤ m)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  sorry

/-- **Control: `record_carry_round_events` needs `he`.** One party outside `A` with `e = −1` and `x = −1`. -/
theorem record_carry_round_events_needs_he :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (A : Finset ι) (hA : A.card ≤ m)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  sorry

/-- **Control: `record_carry_round_events` needs `hA`.** Two parties, both in `A`, `m = 1`. -/
theorem record_carry_round_events_needs_hA :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι)
      (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  sorry

/-- **Control: `record_carry_round_events` needs `hd`.** One party in `A` with `d = 1 > c = 0`. -/
theorem record_carry_round_events_needs_hd :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι)
      (hA : A.card ≤ m) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p)
      (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  sorry

/-- **Control: `record_carry_round_events` needs `hK`.** `x = 1`, `x0 = 0`, `u = 0`, `u0 = 1`. -/
theorem record_carry_round_events_needs_hK :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι)
      (hA : A.card ≤ m) (hd : ∀ p ∈ A, d p ≤ c) (hrec : ∀ p, p ∉ A → x0 p ≤ u p) (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  sorry

/-- **Control: `record_carry_round_events` needs `hrec`.** `x = x0 = 1`, `u = 0`, `u0 = 1`. -/
theorem record_carry_round_events_needs_hrec :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι)
      (hA : A.card ≤ m) (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hnone : ∀ p, p ∉ A → x p ≤ u0),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  sorry

/-- **Control: `record_carry_round_events` needs `hnone`.** `x = x0 = 1`, `u = 1`, `u0 = 0`. -/
theorem record_carry_round_events_needs_hnone :
    ¬ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι) (c K u0 : ℝ) (hc : 0 ≤ c)
      (hK0 : 0 ≤ K) (hu0 : 0 ≤ u0) (u e d x x0 : ι → ℝ) (hu : ∀ p, 0 ≤ u p) (he : ∀ p, 0 ≤ e p) (A : Finset ι)
      (hA : A.card ≤ m) (hd : ∀ p ∈ A, d p ≤ c) (hK : ∀ p, p ∉ A → x p ≤ K * x0 p) (hrec : ∀ p, p ∉ A → x0 p ≤ u p),
      ∑ p ∈ A, d p * e p + ∑ p ∈ Finset.univ \ A, x p * e p ≤
        Veil.hazard m c (fun p => min u0 (K * u p)) e := by
  sorry

end Veil.RoutingControls
