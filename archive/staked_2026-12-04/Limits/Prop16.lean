/-
Limits stated as theorems, part 2: Paper II, Proposition 16 (proofs).
-/
import Limits.Defs

namespace AfS.Limits
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

instance measurableSubtype_nonempty : Nonempty {A : Set Ω // MeasurableSet A} :=
  ⟨⟨∅, MeasurableSet.empty⟩⟩

theorem toReal_le_one (P : Measure Ω) [IsProbabilityMeasure P] (A : Set Ω) : (P A).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem tv_bdd (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    BddAbove (Set.range fun A : {A : Set Ω // MeasurableSet A} => |(P A.1).toReal - (Q A.1).toReal|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨A, rfl⟩
  have h1 := toReal_le_one P A.1
  have h2 := toReal_le_one Q A.1
  have h3 : 0 ≤ (P A.1).toReal := ENNReal.toReal_nonneg
  have h4 : 0 ≤ (Q A.1).toReal := ENNReal.toReal_nonneg
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem le_tv (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Set Ω) (hA : MeasurableSet A) : |(P A).toReal - (Q A).toReal| ≤ tv P Q :=
  le_ciSup (f := fun A : {A : Set Ω // MeasurableSet A} => |(P A.1).toReal - (Q A.1).toReal|)
    (tv_bdd P Q) ⟨A, hA⟩

theorem tv_bounds (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ tv P Q ∧ tv P Q ≤ 1 ∧ tv P P = 0 := by
  have h0 : 0 ≤ tv P Q := (abs_nonneg _).trans (le_tv P Q ∅ MeasurableSet.empty)
  refine ⟨h0, ?_, ?_⟩
  · exact ciSup_le fun A => by
      have h1 := toReal_le_one P A.1
      have h2 := toReal_le_one Q A.1
      have h3 : 0 ≤ (P A.1).toReal := ENNReal.toReal_nonneg
      have h4 : 0 ≤ (Q A.1).toReal := ENNReal.toReal_nonneg
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · refine le_antisymm (ciSup_le fun A => by simp) ?_
    exact (abs_nonneg _).trans (le_tv P P ∅ MeasurableSet.empty)

theorem prop16 (PH PS : Measure Ω)
    [IsProbabilityMeasure PH] [IsProbabilityMeasure PS]
    (admit : Set Ω) (hA : MeasurableSet admit) :
    (PS admit).toReal ≥ (PH admit).toReal - tv PH PS := by
  have := le_tv PH PS admit hA
  have := le_abs_self ((PH admit).toReal - (PS admit).toReal)
  linarith

/-- The same bound in `ℝ≥0∞`, for one measurable event. -/
theorem le_add_tv (PH PS : Measure Ω) [IsProbabilityMeasure PH] [IsProbabilityMeasure PS]
    (B : Set Ω) (hB : MeasurableSet B) : PH B ≤ PS B + ENNReal.ofReal (tv PH PS) := by
  have h := prop16 PH PS B hB
  have htv : 0 ≤ tv PH PS := (tv_bounds PH PS).1
  rw [← ENNReal.ofReal_toReal (measure_ne_top PH B), ← ENNReal.ofReal_toReal (measure_ne_top PS B),
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg htv]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem prop16_randomized {Θ : Type*} [MeasurableSpace Θ]
    (PH PS : Measure Ω) [IsProbabilityMeasure PH] [IsProbabilityMeasure PS]
    (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (admit : Set (Ω × Θ)) (hA : MeasurableSet admit) :
    ((PS.prod ρ) admit).toReal ≥ ((PH.prod ρ) admit).toReal - tv PH PS := by
  have hle : (PH.prod ρ) admit ≤ (PS.prod ρ) admit + ENNReal.ofReal (tv PH PS) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    calc ∫⁻ y, PH ((fun x => (x, y)) ⁻¹' admit) ∂ρ
        ≤ ∫⁻ y, (PS ((fun x => (x, y)) ⁻¹' admit) + ENNReal.ofReal (tv PH PS)) ∂ρ :=
          lintegral_mono fun y => le_add_tv PH PS _ (measurable_prodMk_right hA)
      _ = ∫⁻ y, PS ((fun x => (x, y)) ⁻¹' admit) ∂ρ + ENNReal.ofReal (tv PH PS) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have htv : 0 ≤ tv PH PS := (tv_bounds PH PS).1
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hle
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal htv] at this
  linarith

theorem prop16_alike {Θ : Type*} [MeasurableSpace Θ]
    (PH PS : Measure Ω) [IsProbabilityMeasure PH] [IsProbabilityMeasure PS]
    (ρ : Measure Θ) [IsProbabilityMeasure ρ] (hEq : tv PH PS = 0)
    (admit : Set (Ω × Θ)) :
    (PS.prod ρ) admit = (PH.prod ρ) admit := by
  have hPQ : PS = PH := by
    ext B hB
    have h := le_tv PH PS B hB
    rw [hEq] at h
    have h' : (PH B).toReal = (PS B).toReal := by
      have := abs_nonneg ((PH B).toReal - (PS B).toReal)
      have : |(PH B).toReal - (PS B).toReal| = 0 := le_antisymm h this
      linarith [abs_eq_zero.mp this]
    exact ((ENNReal.toReal_eq_toReal_iff' (measure_ne_top PH B) (measure_ne_top PS B)).mp h').symm
  rw [hPQ]

end AfS.Limits
