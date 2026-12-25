/- veil: release 57, controls for Veil.ShortBounds. PROOFS, 23 December 2026.
The statements are those of statements/ShortBoundsControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`. -/
import Mathlib
import Veil.ShortBounds

/-!
# Veil.ShortBoundsControls: what the short bounds (1), (10), and (9) of Section S5.13 need, and their figures

**(1).** `false_certificate_attained`: at every level, every potency, and every `δ`, one class and one round attain
the bound, and with the certificate false for certain the bound `L₀/ῑ`; `L₀ + δ'` alone is too low.
`found_and_closed_attained`: so for the term of a certificate that is found, at `w = 1` and every `l`.
`own_hazards_need_apart`: own hazards that rest on the checks break the bound exactly when they rise to more than
`1/ῑ` times what is charged, and by how much; `worked_own_hazard`: at `ῑ = 1/2`, a bound of `1/50` and a certain harm.
`late_rise_escapes_the_count`: a chance that rises after the count takes all worth from the count, however long.
`worked_section_ten`: `0.260`, `0.269`, `1.8 × 10⁻⁸`, `1/6000`.

**(10).** `worked_hundred_parties`: six of a hundred equal parties can hold `1/6` of their own work in the high class,
and no more, at a pooled share of `1/100`. `pooled_share_by_the_unit_fails`: charging the pooled share by the unit is
then too low.

**(9).** `unclosed_ties_miss_the_harm`: on a chain of three functions the closed relation gives the harm exactly,
while each function on its own, or the ties taken one step only, gives `0`. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Veil.ShortBoundsControls

open Veil.ShortBounds

/-! ## 1. A certificate that fails -/

/-- (definition) Two coins: the first shows whether the certificate is false, with chance `δ`; the second whether the
harm comes, with chance `b` where the certificate is false and `a` where it holds. -/
noncomputable def coins (a b δ : ℝ) : Measure (Bool × Bool) :=
  ENNReal.ofReal (δ * b) • Measure.dirac (true, true) + ENNReal.ofReal (δ * (1 - b)) • Measure.dirac (true, false) +
    (ENNReal.ofReal ((1 - δ) * a) • Measure.dirac (false, true) +
      ENNReal.ofReal ((1 - δ) * (1 - a)) • Measure.dirac (false, false))

/-- (helper) A mean over the two coins. -/
theorem coins_integral {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1)
    (f : Bool × Bool → ℝ) : ∫ ω, f ω ∂(coins a b δ) = δ * b * f (true, true) + δ * (1 - b) * f (true, false) +
      ((1 - δ) * a * f (false, true) + (1 - δ) * (1 - a) * f (false, false)) := by
  have hi : ∀ (c : ℝ) (x : Bool × Bool), Integrable f (ENNReal.ofReal c • Measure.dirac x) := fun c x =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h1 : 0 ≤ 1 - a := by linarith
  have h2 : 0 ≤ 1 - b := by linarith
  have h3 : 0 ≤ 1 - δ := by linarith
  unfold coins
  rw [integral_add_measure ((hi _ _).add_measure (hi _ _)) ((hi _ _).add_measure (hi _ _)),
    integral_add_measure (hi _ _) (hi _ _), integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg hδ.1 hb.1), ENNReal.toReal_ofReal (mul_nonneg hδ.1 h2),
    ENNReal.toReal_ofReal (mul_nonneg h3 ha.1), ENNReal.toReal_ofReal (mul_nonneg h3 h1)]

/-- (helper) The two coins have total chance `1`. -/
theorem coins_prob {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    IsProbabilityMeasure (coins a b δ) := by
  have h1 : 0 ≤ 1 - a := by linarith
  have h2 : 0 ≤ 1 - b := by linarith
  have h3 : 0 ≤ 1 - δ := by linarith
  constructor
  unfold coins
  simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (mul_nonneg hδ.1 hb.1) (mul_nonneg hδ.1 h2),
    ← ENNReal.ofReal_add (mul_nonneg h3 ha.1) (mul_nonneg h3 h1),
    ← ENNReal.ofReal_add (by linarith [mul_nonneg hδ.1 hb.1, mul_nonneg hδ.1 h2])
      (by linarith [mul_nonneg h3 ha.1, mul_nonneg h3 h1])]
  have : δ * b + δ * (1 - b) + ((1 - δ) * a + (1 - δ) * (1 - a)) = 1 := by ring
  rw [this, ENNReal.ofReal_one]

/-- (helper) A chance over the two coins. -/
theorem coins_real {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    (coins a b δ).real {ω | ω.2 = true} = (1 - δ) * a + δ * b ∧ (coins a b δ).real {ω | ω.1 = true} = δ := by
  constructor
  · rw [← integral_indicator_one (by measurability), coins_integral ha hb hδ]
    simp; ring
  · rw [← integral_indicator_one (by measurability), coins_integral ha hb hδ]
    simp; ring

/-- (helper) Given whether the certificate is false, the harm has chance `b` or `a`. -/
theorem coins_cond {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    ((coins a b δ)⟦{ω | ω.2 = true}|MeasurableSpace.comap Prod.fst ⊤⟧) =ᵐ[coins a b δ]
      fun ω => if ω.1 = true then b else a := by
  have := coins_prob ha hb hδ
  have hm : MeasurableSpace.comap (Prod.fst : Bool × Bool → Bool) ⊤ ≤ (inferInstance : MeasurableSpace (Bool × Bool)) :=
    measurable_fst.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (Integrable.of_finite) (fun _ _ _ => Integrable.of_finite)
    (fun s hs _ => ?_) ?_).symm
  · obtain ⟨t, _, rfl⟩ := hs
    rw [← integral_indicator (measurable_fst (MeasurableSet.of_discrete (s := t))),
      ← integral_indicator (measurable_fst (MeasurableSet.of_discrete (s := t))), coins_integral ha hb hδ,
      coins_integral ha hb hδ]
    by_cases h1 : true ∈ t <;> by_cases h2 : false ∈ t <;> simp [h1, h2] <;> ring
  · refine (Measurable.stronglyMeasurable ?_).aestronglyMeasurable
    exact (measurable_from_top (f := fun x : Bool => if x = true then b else a)).comp (comap_measurable _)

/-- (definition) One round, one party, one class with exposure `1`, charged at the level `iota` and the own hazard
`u`; the certificate is false where the first coin says so, and the harm comes where the second does. -/
noncomputable def oneRound {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) (g iota u : ℝ)
    (hg : 0 ≤ g) (hi0 : 0 < iota) (hi1 : iota ≤ 1) (hu : 0 ≤ u) : ClassLedger (coins a b δ) (Fin 1) (Fin 1) where
  γ := g
  m := 1
  e := fun t _ _ _ => if t = 0 then 1 else 0
  lev := fun _ _ _ _ => iota
  ib := fun _ => iota
  u := fun _ _ _ => u
  L₀ := g * iota + u
  S := fun t => if t = 0 then {ω | ω.2 = true} else ∅
  D := fun _ => ∅
  B := fun _ _ => {ω | ω.1 = true}
  info := fun _ => MeasurableSpace.comap Prod.fst ⊤
  δ := fun _ => δ
  δ' := 0
  γ_nonneg := hg
  m_le := by simp
  e_nonneg := fun t _ _ _ => by split_ifs <;> norm_num
  u_nonneg := fun _ _ _ => hu
  ib_pos := fun _ => hi0
  ib_le_one := fun _ => hi1
  lev_ge := fun _ _ _ _ => le_rfl
  e_meas := fun _ _ _ => measurable_const
  lev_meas := fun _ _ _ => measurable_const
  u_meas := fun _ _ => measurable_const
  S_meas := fun t => by split_ifs <;> measurability
  D_meas := fun _ => MeasurableSet.empty
  info_le := fun _ => measurable_fst.comap_le
  B_info := fun _ _ => ⟨{true}, trivial, by ext ω; simp⟩
  false_le := fun _ => by rw [Set.iUnion_const, (coins_real ha hb hδ).2]
  other_le := by simp
  spend := fun _ T => by
    have h1 : ∀ t : ℕ, g * topSum 1 (fun _ : Fin 1 => ∑ _j : Fin 1, iota * if t = 0 then (1 : ℝ) else 0) +
        ∑ _p : Fin 1, u * ∑ _j : Fin 1, (if t = 0 then (1 : ℝ) else 0) = if t = 0 then g * iota + u else 0 := by
      intro t
      rw [topSum_const 1 _ (by simp)]
      by_cases ht : t = 0 <;> simp [ht]
    rw [sum_congr rfl fun t _ => h1 t, sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact add_nonneg (mul_nonneg hg hi0.le) hu

/-- (helper) The harm of `oneRound`. -/
theorem oneRound_harm {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) (g iota u : ℝ)
    (hg : 0 ≤ g) (hi0 : 0 < iota) (hi1 : iota ≤ 1) (hu : 0 ≤ u) :
    (coins a b δ).real (⋃ t, (oneRound ha hb hδ g iota u hg hi0 hi1 hu).S t) = (1 - δ) * a + δ * b := by
  rw [← (coins_real ha hb hδ).1]
  congr 1
  ext ω
  simp only [oneRound, Set.mem_iUnion]
  refine ⟨fun ⟨t, ht⟩ => ?_, fun h => ⟨0, by simpa using h⟩⟩
  by_cases h : t = 0 <;> simp [h] at ht
  simpa using ht

/-- (helper) The true hazard of `oneRound`: an escape at the level charged, or for certain where the certificate is
false, and an own hazard `v` a unit there. -/
theorem oneRound_covered {a b δ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) (g iota u v : ℝ)
    (hg : 0 ≤ g) (hi0 : 0 < iota) (hi1 : iota ≤ 1) (hu : 0 ≤ u) (hab : a = g * iota + u) (hbv : b = g + v) :
    (oneRound ha hb hδ g iota u hg hi0 hi1 hu).Covered (fun _ => 1) fun _ _ _ ω => if ω.1 = true then v else u := by
  have := coins_prob ha hb hδ
  intro t
  refine ⟨fun _ => univ, fun _ _ ω => if ω.1 = true then 1 else iota, fun _ => by simp [oneRound], fun _ _ ω hω => ?_,
    fun _ _ ω hω => ?_, ?_⟩
  · have h1 : ω.1 ≠ true := hω
    simp [oneRound, h1]
  · have h1 : ω.1 = true := hω
    simp [h1]
  · by_cases ht : t = 0
    · subst ht
      filter_upwards [coins_cond ha hb hδ] with ω hω
      have h1 : (oneRound ha hb hδ g iota u hg hi0 hi1 hu).S 0 ∩
          ((oneRound ha hb hδ g iota u hg hi0 hi1 hu).D 0)ᶜ = {ω | ω.2 = true} := by
        ext ω; simp [oneRound]
      rw [h1]
      refine hω.le.trans (le_of_eq ?_)
      by_cases h2 : ω.1 = true <;> simp [oneRound, h2, hab, hbv]
    · have h1 : (oneRound ha hb hδ g iota u hg hi0 hi1 hu).S t ∩
          ((oneRound ha hb hδ g iota u hg hi0 hi1 hu).D t)ᶜ = ∅ := by
        ext ω; simp [oneRound, ht]
      rw [h1]
      have h2 : ((coins a b δ)⟦(∅ : Set (Bool × Bool))|(oneRound ha hb hδ g iota u hg hi0 hi1 hu).info t⟧) = 0 := by
        rw [Set.indicator_empty]; exact condExp_zero
      rw [h2]
      refine Filter.Eventually.of_forall fun ω => ?_
      simp [oneRound, ht]

/-- **The bound of (1) is attained (Section S5.13(1)).** For every level `ῑ` in `(0, 1]`, every potency `c` in `[0,
1]`, and every chance `δ` that the certificate is ever false, a ledger with one class and one round has an allowance
of `c ῑ`, keeps every premise of `false_certificates`, and comes to harm with exactly the chance that the theorem
allows. With the certificate false for certain it comes to harm with exactly `L₀/ῑ`, as `every_certificate_false`
allows. And wherever `c`, `δ`, and `1 − ῑ` are above `0`, `L₀ + δ'` alone would be too low. -/
theorem false_certificate_attained (iota c δ : ℝ) (hi0 : 0 < iota) (hi1 : iota ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1)
    (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ) (X : ClassLedger μ (Fin 1) (Fin 1)),
      X.Covered (fun _ => 1) (fun t _ p => X.u t p) ∧ X.ib 0 = iota ∧ X.L₀ = c * iota ∧ X.δ 0 = δ ∧ X.δ' = 0 ∧
      μ.real (⋃ t, X.S t) = X.L₀ + X.δ' + ∑ j, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) ∧
      (δ = 1 → μ.real (⋃ t, X.S t) = X.L₀ / univ.inf' univ_nonempty X.ib + X.δ') ∧
      (0 < c → 0 < δ → iota < 1 → X.L₀ + X.δ' < μ.real (⋃ t, X.S t)) := by
  have ha : 0 ≤ c * iota + 0 ∧ c * iota + 0 ≤ 1 := by
    rw [add_zero]; exact ⟨mul_nonneg hc.1 hi0.le, (mul_le_of_le_one_left hi0.le hc.2).trans hi1⟩
  have hb : 0 ≤ c + 0 ∧ c + 0 ≤ 1 := by rwa [add_zero]
  have hcov := oneRound_covered ha hb hδ c iota 0 0 hc.1 hi0 hi1 le_rfl rfl rfl
  have hh := oneRound_harm ha hb hδ c iota 0 hc.1 hi0 hi1 le_rfl
  have hq : c * iota * ((1 - iota) / iota) = c * (1 - iota) := by field_simp
  have hq1 : c * (1 - iota) ≤ 1 := (mul_le_of_le_one_left (by linarith) hc.2).trans (by linarith)
  refine ⟨coins (c * iota + 0) (c + 0) δ, coins_prob ha hb hδ, oneRound ha hb hδ c iota 0 hc.1 hi0 hi1 le_rfl, ?_,
    rfl, add_zero _, rfl, rfl, ?_, fun h1 => ?_, fun h1 h2 h3 => ?_⟩
  · convert hcov using 5 with t j p ω
    simp [oneRound]
  · rw [hh]
    simp only [oneRound, univ_unique, sum_singleton, add_zero]
    rw [hq, min_eq_right hq1]; ring
  · rw [hh]
    have h2 : univ.inf' univ_nonempty (oneRound ha hb hδ c iota 0 hc.1 hi0 hi1 le_rfl).ib = iota := by
      simp [oneRound]
    rw [h2]
    simp only [oneRound, add_zero, h1]
    field_simp; ring
  · rw [hh]
    simp only [oneRound, add_zero]
    nlinarith [mul_pos (mul_pos h1 h2) (sub_pos.mpr h3)]

/-- **Own hazards that rest on the checks (Section S5.13(1)).** Let an own hazard be charged at `κ` a unit, the
certificate be false with chance `δ`, and the own hazard be `κ'` where it is, `κ/ῑ ≤ κ' ≤ 1`. In a ledger with one
class and one round the chance of a severe harm is then the bound of `false_certificates` plus `δ (κ' − κ/ῑ)`. So the
bound fails as soon as the own hazard rises to more than `1/ῑ` times what is charged, and holds, with equality, at a
rise of exactly `1/ῑ`: that the own hazards be certified apart from the checks is needed only past that point. -/
theorem own_hazards_need_apart (iota κ κ' δ : ℝ) (hi0 : 0 < iota) (hi1 : iota ≤ 1) (hκ : 0 ≤ κ)
    (hκκ' : κ / iota ≤ κ') (hκ' : κ' ≤ 1) (hδ : 0 ≤ δ ∧ δ ≤ 1) :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ) (X : ClassLedger μ (Fin 1) (Fin 1)),
      X.Covered (fun _ => 1) (fun _ _ _ ω => if ω.1 = true then κ' else κ) ∧
      (∀ t p ω, X.u t p ω = κ) ∧ (∀ j t, X.B j t = {ω | ω.1 = true}) ∧ X.ib 0 = iota ∧ X.δ 0 = δ ∧
      μ.real (⋃ t, X.S t) =
        X.L₀ + X.δ' + ∑ j, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) + δ * (κ' - κ / iota) := by
  have hκi : κ ≤ κ / iota := le_div_self hκ hi0 hi1
  have ha : 0 ≤ 0 * iota + κ ∧ 0 * iota + κ ≤ 1 := by constructor <;> linarith
  have hb : 0 ≤ 0 + κ' ∧ 0 + κ' ≤ 1 := by constructor <;> linarith
  refine ⟨coins (0 * iota + κ) (0 + κ') δ, coins_prob ha hb hδ, oneRound ha hb hδ 0 iota κ le_rfl hi0 hi1 hκ,
    oneRound_covered ha hb hδ 0 iota κ κ' le_rfl hi0 hi1 hκ rfl rfl, fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, ?_⟩
  rw [oneRound_harm ha hb hδ 0 iota κ le_rfl hi0 hi1 hκ]
  simp only [oneRound, univ_unique, sum_singleton, add_zero, zero_mul, zero_add]
  have hq : κ * ((1 - iota) / iota) = κ / iota - κ := by field_simp
  rw [hq, min_eq_right (by linarith)]; ring

/-- **The same in figures.** At `ῑ = 1/2`, an own hazard charged at `1/100` that becomes `1` when the certificate is
false, as it is for certain: the bound is `1/50`, and the harm is certain. -/
theorem worked_own_hazard : ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
    (X : ClassLedger μ (Fin 1) (Fin 1)), X.Covered (fun _ => 1) (fun _ _ _ ω => if ω.1 = true then 1 else 1 / 100) ∧
      (∀ t p ω, X.u t p ω = 1 / 100) ∧ μ.real (⋃ t, X.S t) = 1 ∧
        X.L₀ + X.δ' + ∑ j, X.δ j * min 1 (X.L₀ * ((1 - X.ib j) / X.ib j)) = 1 / 50 := by
  have ha : 0 ≤ 0 * (1 / 2 : ℝ) + 1 / 100 ∧ 0 * (1 / 2 : ℝ) + 1 / 100 ≤ 1 := by norm_num
  have hb : 0 ≤ (0 : ℝ) + 1 ∧ (0 : ℝ) + 1 ≤ 1 := by norm_num
  have hδ : 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 := by norm_num
  refine ⟨coins _ _ 1, coins_prob ha hb hδ, oneRound ha hb hδ 0 (1 / 2) (1 / 100) le_rfl (by norm_num) (by norm_num)
    (by norm_num), oneRound_covered ha hb hδ 0 _ _ 1 le_rfl _ _ _ rfl rfl, fun _ _ _ => rfl, ?_, ?_⟩
  · rw [oneRound_harm]; norm_num
  · simp only [oneRound, univ_unique, sum_singleton]; norm_num

/-- **A chance that rises after the count (Section S5.13(1), "The same for one count").** However many draws `n` are
taken before the class opens, each clean for certain, and whatever `s̄` and `ρ` the class is charged at: if every unit
escapes the checks afterwards, the count adds `L₀ (1 − ῑ)/ῑ` in full, the most that any false certificate can. So
`one_count` needs the chance to be the same after the count as during it. -/
theorem late_rise_escapes_the_count (n : ℕ) (s ρ c : ℝ) (hs1 : s ≤ 1) (hρ : ρ ^ 2 ≤ 1)
    (hi0 : 0 < s + (1 - s) * ρ ^ 2) (hc : 0 ≤ c ∧ c ≤ 1) :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ) (X : ClassLedger μ (Fin 1) (Fin 1))
      (M : Fin n → Set (Bool × Bool)), (∀ i, μ.real (M i) = 0) ∧ iIndepSet M μ ∧ (⋂ i, (M i)ᶜ) = Set.univ ∧
      X.Covered (fun _ => 1) (fun t _ p => X.u t p) ∧ X.ib 0 = s + (1 - s) * ρ ^ 2 ∧
      X.L₀ = c * (s + (1 - s) * ρ ^ 2) ∧ X.δ' = 0 ∧
      μ.real (⋃ t, X.S t) = X.L₀ + X.L₀ * ((1 - X.ib 0) / X.ib 0) := by
  have hi1 : s + (1 - s) * ρ ^ 2 ≤ 1 := by nlinarith
  obtain ⟨μ, h1, X, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
    false_certificate_attained (s + (1 - s) * ρ ^ 2) c 1 hi0 hi1 hc ⟨zero_le_one, le_rfl⟩
  refine ⟨μ, h1, X, fun _ => ∅, fun _ => by simp, ?_, by simp, h2, h3, h4, h6, ?_⟩
  · rw [iIndepSet_iff_meas_biInter fun _ => MeasurableSet.empty]
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · rw [prod_eq_zero hi measure_empty]
      exact measure_mono_null (Set.biInter_subset_of_mem hi) measure_empty
  · rw [h8 rfl, h6, add_zero]
    have h9 : univ.inf' univ_nonempty X.ib = X.ib 0 := by
      simp [univ_unique]
    have h10 : X.ib 0 ≠ 0 := by rw [h3]; exact hi0.ne'
    rw [h9]; field_simp; ring

/-- (helper) A uniform draw from finitely many outcomes has total chance `1`. -/
theorem uniform_prob (N : ℕ) : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin (N + 1)))) := by
  exact isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- (definition) The rounds of a class that a finding closes: one party, one class charged at the level `iota`, potency
`1/N`, exposure `1` in the rounds `0` to `l`, and in round `t` of those a harm with chance `1/N`, never two harms. The
certificate is false for certain, and is found in round `0`. -/
noncomputable def openRounds (l N : ℕ) (iota : ℝ) (hi0 : 0 < iota) (hi1 : iota ≤ 1) :
    ClassLedger (uniformOn (Set.univ : Set (Fin (N + 1)))) (Fin 1) (Fin 1) where
  γ := 1 / (N + 1)
  m := 1
  e := fun t _ _ _ => if t ≤ l then 1 else 0
  lev := fun _ _ _ _ => iota
  ib := fun _ => iota
  u := fun _ _ _ => 0
  L₀ := (l + 1) * (1 / (N + 1) * iota)
  S := fun t => {k | k.val = t ∧ t ≤ l}
  D := fun _ => ∅
  B := fun _ _ => Set.univ
  info := fun _ => ⊥
  δ := fun _ => 1
  δ' := 0
  γ_nonneg := by positivity
  m_le := by simp
  e_nonneg := fun t _ _ _ => by split_ifs <;> norm_num
  u_nonneg := fun _ _ _ => le_rfl
  ib_pos := fun _ => hi0
  ib_le_one := fun _ => hi1
  lev_ge := fun _ _ _ _ => le_rfl
  e_meas := fun _ _ _ => measurable_const
  lev_meas := fun _ _ _ => measurable_const
  u_meas := fun _ _ => measurable_const
  S_meas := fun _ => MeasurableSet.of_discrete
  D_meas := fun _ => MeasurableSet.empty
  info_le := fun _ => bot_le
  B_info := fun _ _ => MeasurableSet.univ
  false_le := fun _ => by have := uniform_prob N; exact measureReal_le_one
  other_le := by simp
  spend := fun _ T => by
    have hi := hi0.le
    have h1 : ∀ t : ℕ, 1 / ((N : ℝ) + 1) * topSum 1 (fun _ : Fin 1 => ∑ _j : Fin 1, iota * if t ≤ l then (1 : ℝ)
        else 0) + ∑ _p : Fin 1, (0 : ℝ) * ∑ _j : Fin 1, (if t ≤ l then (1 : ℝ) else 0) =
        if t ≤ l then 1 / ((N : ℝ) + 1) * iota else 0 := by
      intro t
      rw [topSum_const 1 _ (by simp)]
      by_cases ht : t ≤ l <;> simp [ht]
    rw [sum_congr rfl fun t _ => h1 t, ← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h2 : ((range T).filter fun t => t ≤ l).card ≤ (range (l + 1)).card :=
      card_le_card fun t ht => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ht).2)
    rw [card_range] at h2
    exact_mod_cast h2

/-- **The term of a certificate that is found is attained (Section S5.13(1)).** For every level `ῑ`, every `l`, and
every `N ≥ l`: a ledger whose one class has a false certificate for certain, found in round `0` with chance `w = 1`,
and holds an exposure of `T̄ = 1` in the rounds `0` to `l`, keeps every premise of `found_and_closed`, and comes to
harm with exactly the chance that theorem allows, `L₀ + δ γ (1 − ῑ) T̄ (1/w + l) = (l + 1)/(N + 1)`. -/
theorem found_and_closed_attained (l N : ℕ) (hN : l ≤ N) (iota : ℝ) (hi0 : 0 < iota) (hi1 : iota ≤ 1) :
    ∃ (μ : Measure (Fin (N + 1))) (_ : IsProbabilityMeasure μ) (X : ClassLedger μ (Fin 1) (Fin 1))
      (Found : ℕ → Set (Fin (N + 1))), X.Covered (fun _ => 1) (fun t _ p => X.u t p) ∧
      (∀ s t, s < t → MeasurableSet[X.info t] (Found s)) ∧
      (∀ t, ∀ᵐ ω ∂μ, ω ∈ X.B 0 t → (∀ s < t, ω ∉ Found s) → (1 : ℝ) ≤ (μ⟦Found t|X.info t⟧) ω) ∧
      (∀ s t ω, ω ∈ Found s → s + l < t → ∀ p, X.e t 0 p ω = 0) ∧
      (∀ t ω, topSum X.m (fun p => X.e t 0 p ω) ≤ 1) ∧ X.ib 0 = iota ∧ X.δ 0 = 1 ∧ X.δ' = 0 ∧
      μ.real (⋃ t, X.S t) = X.L₀ + X.δ' + X.δ 0 * (X.γ * (1 - X.ib 0) * 1 * (1 / 1 + l)) ∧
      μ.real (⋃ t, X.S t) = (l + 1) / (N + 1) := by
  set μ := uniformOn (Set.univ : Set (Fin (N + 1))) with hμ
  have hprob : IsProbabilityMeasure μ := uniform_prob N
  set X := openRounds l N iota hi0 hi1 with hX
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  -- the chance of a set of `k` outcomes
  have hreal : ∀ s : Finset (Fin (N + 1)), μ.real (s : Set (Fin (N + 1))) = s.card / (N + 1) := fun s => by
    rw [measureReal_def, hμ, uniformOn_univ, Measure.count_apply_finset, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have hS : ∀ t, μ.real (X.S t) = if t ≤ l then 1 / ((N : ℝ) + 1) else 0 := fun t => by
    by_cases ht : t ≤ l
    · have h1 : X.S t = (({⟨t, by omega⟩} : Finset (Fin (N + 1))) : Set (Fin (N + 1))) := by
        ext k; simp [hX, openRounds, ht, Fin.ext_iff]
      rw [h1, hreal]; simp [ht]
    · have h1 : X.S t = ∅ := by ext k; simp [hX, openRounds, ht]
      rw [h1]; simp [ht]
  have hall : μ.real (⋃ t, X.S t) = (l + 1) / (N + 1) := by
    have h1 : (⋃ t, X.S t) = ((univ.filter fun k : Fin (N + 1) => k.val ≤ l : Finset (Fin (N + 1))) :
        Set (Fin (N + 1))) := by
      ext k; simp [hX, openRounds]
    have h2 : (univ.filter fun k : Fin (N + 1) => k.val ≤ l).card = l + 1 := by
      have h3 : (univ.filter fun k : Fin (N + 1) => k.val ≤ l) = (univ.filter fun k : Fin (N + 1) => k.val < l + 1) :=
        filter_congr fun k _ => Nat.lt_succ_iff.symm
      rw [h3, Fin.card_filter_val_lt]; omega
    rw [h1, hreal, h2]; push_cast; ring
  refine ⟨μ, hprob, X, fun t => if t = 0 then Set.univ else ∅, fun t => ?_, fun s t _ => ?_,
    fun t => ?_, fun s t ω hs hst p => ?_, fun t ω => ?_, rfl, rfl, rfl, ?_, hall⟩
  · refine ⟨fun _ => univ, fun _ _ _ => 1, fun _ => by simp [hX, openRounds], fun _ _ ω hω => ?_,
      fun _ _ _ _ => le_rfl, ?_⟩
    · exact absurd (Set.mem_univ ω) hω
    · have h1 : X.S t ∩ (X.D t)ᶜ = X.S t := by simp [hX, openRounds]
      have h2 : X.info t = ⊥ := rfl
      rw [h1, h2, condExp_bot]
      refine Filter.Eventually.of_forall fun ω => ?_
      show ∫ x, (X.S t).indicator (fun _ => (1 : ℝ)) x ∂μ ≤ _
      rw [show (fun _ : Fin (N + 1) => (1 : ℝ)) = 1 from rfl, integral_indicator_one MeasurableSet.of_discrete, hS t]
      by_cases ht : t ≤ l <;> simp [hX, openRounds, ht]
  · by_cases h1 : s = 0 <;> simp [h1]
  · have h2 : X.info t = ⊥ := rfl
    refine Filter.Eventually.of_forall fun ω _ h1 => ?_
    have h3 : t = 0 := by
      by_contra h4
      exact h1 0 (Nat.pos_of_ne_zero h4) (by simp)
    subst h3
    rw [h2, condExp_bot]
    simp
  · have h1 : s = 0 := by
      by_contra h2
      simp [h2] at hs
    have h2 : ¬t ≤ l := by omega
    simp [hX, openRounds, h2]
  · show topSum 1 (fun _ : Fin 1 => if t ≤ l then (1 : ℝ) else 0) ≤ 1
    rw [topSum_const 1 _ (by simp)]
    split_ifs <;> norm_num
  · rw [hall]
    simp only [hX, openRounds]
    field_simp; ring

set_option exponentiation.threshold 1000 in
/-- **The figures of Section 10's round (Section S5.13(1)).** At `L₀ = 9/1000`, `s̄ = 1/100`, and `ρ_A = 0.154`, so that
`ῑ = 0.0335`: `L₀ (1 − ῑ)/ῑ` rounds to `0.260` and `L₀/ῑ` to `0.269`; and at `866` clean draws the most that a wrong
count adds rounds to `1.8 × 10⁻⁸`. And `866` is the least number of clean draws at which
`(1 − s̄)^n` is at most `1/6000`. -/
theorem worked_section_ten (L₀ s ρ ib : ℝ) (hL : L₀ = 9 / 1000) (hs : s = 1 / 100) (hρ : ρ = 154 / 1000)
    (hib : ib = s + (1 - s) * ρ ^ 2) :
    |ib - 0.0335| < 0.00005 ∧ |L₀ * ((1 - ib) / ib) - 0.260| < 0.0005 ∧ |L₀ / ib - 0.269| < 0.0005 ∧
      |L₀ * (1 - ρ ^ 2) / ib * ((1 - s) ^ (866 + 1) * (866 : ℝ) ^ 866 / ((866 : ℝ) + 1) ^ (866 + 1)) - 1.8e-8| <
        0.05e-8 ∧ (1 - s) ^ 866 ≤ 1 / 6000 ∧ 1 / 6000 < (1 - s) ^ 865 := by
  subst hL hs hρ hib
  refine ⟨?_, ?_, ?_, ?_, by norm_num, by norm_num⟩ <;> rw [abs_lt] <;> constructor <;> norm_num

/-! ## 2. Work labeled low -/

/-- **A hundred equal parties (Section S5.13(10)).** With a hundred parties of equal exposure `x > 0` labeled low, six
of them the adversary's, and a pooled share `r̄ = 1/100`, all the truly high work can be the adversary's: the six then
hold `1/6` of their own exposure in it, and no allocation within the share gives any six parties more. -/
theorem worked_hundred_parties (x : ℝ) (hx : 0 < x) :
    (∃ H : Fin 100 → ℝ, (∀ p, 0 ≤ H p) ∧ (∀ p, H p ≤ x) ∧ ∑ p, H p ≤ 1 / 100 * ∑ _p : Fin 100, x ∧
      ∑ p ∈ univ.filter (fun p : Fin 100 => p.val < 6), H p =
        1 / 6 * ∑ _p ∈ univ.filter (fun p : Fin 100 => p.val < 6), x) ∧
    ∀ H : Fin 100 → ℝ, (∀ p, 0 ≤ H p) → ∑ p, H p ≤ 1 / 100 * ∑ _p : Fin 100, x →
      ∀ A : Finset (Fin 100), A.card = 6 → ∑ p ∈ A, H p ≤ 1 / 6 * ∑ _p ∈ A, x := by
  have hc : (univ.filter fun p : Fin 100 => p.val < 6).card = 6 := by decide
  refine ⟨⟨fun p => if p.val < 6 then x / 6 else 0, fun p => ?_, fun p => ?_, ?_, ?_⟩, fun H h0 h1 A hA => ?_⟩
  · dsimp only; split_ifs <;> linarith
  · dsimp only; split_ifs <;> linarith
  · rw [← sum_filter, sum_const, hc, sum_const, card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]; push_cast; linarith
  · rw [← sum_filter, filter_filter]
    simp only [and_self, sum_const, hc, nsmul_eq_mul]; push_cast; ring
  · have h2 : ∑ p ∈ A, H p ≤ ∑ p, H p := sum_le_sum_of_subset_of_nonneg (subset_univ A) fun p _ _ => h0 p
    refine (h2.trans h1).trans (le_of_eq ?_)
    rw [sum_const, sum_const, hA, card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]; push_cast; ring

/-- **Charging the pooled share by the unit (Section S5.13(10)).** The same round of a hundred equal parties, at any
charges `0 ≤ c_low < c_high`: there is truly high work within the certified `1/100` of the exposure labeled low whose
deliberate charge is `c_low` a unit of `Top_6` plus `1/6` of the difference, while `c_low + (c_high − c_low)/100` a
unit is less. -/
theorem pooled_share_by_the_unit_fails (x cl ch : ℝ) (hx : 0 < x) (hcl : 0 ≤ cl) (hch : cl < ch) :
    ∃ H : Fin 100 → ℝ, (∀ p, 0 ≤ H p) ∧ (∀ p, H p ≤ x) ∧ ∑ p, H p ≤ 1 / 100 * ∑ _p : Fin 100, x ∧
      topSum 6 (fun p => cl * (x - H p) + ch * H p) = (cl + 1 / 6 * (ch - cl)) * topSum 6 (fun _ : Fin 100 => x) ∧
      (cl + 1 / 100 * (ch - cl)) * topSum 6 (fun _ : Fin 100 => x) <
        topSum 6 (fun p => cl * (x - H p) + ch * H p) := by
  have hT : topSum 6 (fun _ : Fin 100 => x) = 6 * x := by
    rw [topSum_const 6 x (by simp)]; norm_num
  have hE : ∑ _p : Fin 100, x = 100 * x := by simp
  obtain ⟨_, H, _, h0, h1, _, _, h2, h3⟩ := labeled_low_attained (m := 6) (by simp) (fun _ : Fin 100 => x)
    (fun _ => hx.le) cl ch (1 / 100) hcl hch.le (by norm_num)
  have h4 : min (topSum 6 fun _ : Fin 100 => x) (1 / 100 * ∑ _p : Fin 100, x) = x := by
    rw [hT, hE, min_eq_right (by linarith)]; ring
  rw [h4, hT] at h3
  have h5 : topSum 6 (fun p => cl * (x - H p) + ch * H p) = (cl + 1 / 6 * (ch - cl)) * (6 * x) := by
    refine h3.trans ?_; ring
  refine ⟨H, h0, h1, h2, by rw [hT, h5], ?_⟩
  rw [hT, h5]
  exact mul_lt_mul_of_pos_right (by linarith) (by linarith)

/-! ## 3. A capture that seats others -/

/-- (definition) A chain of three functions: the holder of `0` can seat `1`, and the holder of `1` can seat `2`. -/
def chain (f g : Fin 3) : Prop := g.val = f.val + 1

/-- (definition) Whether a tie of the chain holds is decidable. -/
instance chainDecidable (f g : Fin 3) : Decidable (chain f g) := by
  unfold chain; infer_instance

/-- (helper) Along the chain a function reaches those at or after it, and only those. -/
theorem chain_reaches (f g : Fin 3) : Relation.ReflTransGen chain f g ↔ f ≤ g := by
  constructor
  · intro h
    induction h with
    | refl => exact le_rfl
    | tail _ h1 ih => exact ih.trans (by unfold chain at h1; omega)
  · intro h
    have h01 : Relation.ReflTransGen chain 0 1 := .single (by simp [chain])
    have h12 : Relation.ReflTransGen chain 1 2 := .single (by simp [chain])
    fin_cases f <;> fin_cases g <;> first
      | exact .refl
      | exact h01
      | exact h12
      | exact h01.trans h12
      | exact absurd h (by decide)

open Classical in
/-- **The closure and the relation are both needed (Section S5.13(9)).** Function `0` is captured in round `0` for
certain, its holder seats `1` in round `1`, and the holder of `1` seats `2` in round `2`; a severe harm comes through
`2` for certain, and through `0` and `1` never. Every premise of `seated_capture_charge` holds with `π = (1, 0, 0)`
and `h = (0, 0, 1)`, and its bound, `1`, is the chance of the harm. With each function's own `h` in place of the sum,
or with the ties taken one step only and not closed under chains, the sum is `0`. -/
theorem unclosed_ties_miss_the_harm (μ : Measure Unit) [IsProbabilityMeasure μ] :
    ∃ (F : Filtration ℕ (inferInstance : MeasurableSpace Unit)) (σ : Fin 3 → Unit → WithTop ℕ)
      (hσ : ∀ f, IsStoppingTime F (σ f)) (H : Fin 3 → Set Unit) (h π : Fin 3 → ℝ),
      (∀ g, ∀ ω ∈ H g, σ g ω ≠ ⊤) ∧ (∀ g, 0 ≤ h g) ∧
      (∀ g, ∀ᵐ ω ∂μ, σ g ω ≠ ⊤ → (μ⟦H g|(hσ g).measurableSpace⟧) ω ≤ h g) ∧
      (∀ f, μ.real {ω | σ f ω ≠ ⊤ ∧ ∀ g, g ≠ f → Relation.ReflTransGen chain g f → ¬ σ g ω < σ f ω} ≤ π f) ∧
      μ.real (⋃ g, H g) = 1 ∧ ∑ f, π f * ∑ g ∈ univ.filter (Relation.ReflTransGen chain f), h g = 1 ∧
      ∑ f, π f * h f = 0 ∧ ∑ f, π f * ∑ g ∈ univ.filter (fun g => g = f ∨ chain f g), h g = 0 := by
  refine ⟨⊤, fun f _ => ((f.val : ℕ) : WithTop ℕ), fun f => isStoppingTime_const _ _, fun g => {_ω | g = 2},
    fun g => if g = 2 then 1 else 0, fun f => if f = 0 then 1 else 0, fun g ω _ => WithTop.coe_ne_top,
    fun g => by dsimp only; split_ifs <;> norm_num, fun g => ?_, fun f => ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    by_cases hg : g = 2
    · have h1 : {_ω : Unit | g = 2} = Set.univ := by simp [hg]
      rw [h1, Set.indicator_univ, condExp_const ((isStoppingTime_const _ _).measurableSpace_le)]
      simp [hg]
    · have h1 : {_ω : Unit | g = 2} = ∅ := by simp [hg]
      rw [h1, Set.indicator_empty]
      have h2 := condExp_zero (μ := μ) (E := ℝ)
        (m := (isStoppingTime_const (⊤ : Filtration ℕ (inferInstance : MeasurableSpace Unit)) g.val).measurableSpace)
      refine Filter.Eventually.of_forall fun ω _ => ?_
      simp [hg]
  · by_cases hf : f = 0
    · simp only [hf, ite_true]; exact measureReal_le_one
    · have h1 : {ω : Unit | ((f.val : ℕ) : WithTop ℕ) ≠ ⊤ ∧ ∀ g : Fin 3, g ≠ f → Relation.ReflTransGen chain g f →
          ¬ ((g.val : ℕ) : WithTop ℕ) < ((f.val : ℕ) : WithTop ℕ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall, not_not]
        refine fun _ => ⟨0, fun h => hf h.symm, (chain_reaches 0 f).mpr (Fin.zero_le f), ?_⟩
        exact_mod_cast Fin.pos_of_ne_zero hf
      rw [h1]; simp [hf]
  · have h1 : (⋃ g : Fin 3, {_ω : Unit | g = 2}) = Set.univ := by ext ω; simp
    rw [h1, probReal_univ]
  · simp [Fin.sum_univ_three, chain_reaches]
  · simp
  · simp [Fin.sum_univ_three, chain]

end Veil.ShortBoundsControls
