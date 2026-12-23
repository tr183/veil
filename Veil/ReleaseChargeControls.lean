/-
veil: release 56, negative controls for `Veil.ReleaseCharge` (Proposition 5.10). PROOFS, 23 December 2026.
The statements are those of statements/ReleaseChargeControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.ReleaseCharge

/-!
# Veil.ReleaseChargeControls: where the charge for a release is sharp, and why it is entered whole

1. `installments_not_enough`: charging `π` times each round's amount as the rounds come is not enough when the same
   allowance pays for other harm.
2. `disjoint_harms_attain`: harms that are disjoint given that the release is harmful attain `π Γ` when `Γ ≤ 1`.
3. `catch_attained`: the bound of a catch is attained when a finding ends the service at once. Without a finding harm is
   certain in the end (`Veil.BlindRaceControls.tests_never_blind`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.BlindRace

namespace Veil.ReleaseChargeControls

/-- (definition) The measure on a finite set with the weights `p`. -/
noncomputable def weights {S : Type*} [Fintype S] [MeasurableSpace S] (p : S → ℝ) : Measure S :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac i

/-- (helper) The chance of a set under given weights. -/
theorem weights_real {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] (p : S → ℝ)
    (hp : ∀ i, 0 ≤ p i) (A : Set S) [DecidablePred (· ∈ A)] : (weights p).real A = ∑ i, if i ∈ A then p i else 0 := by
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [measureReal_def, weights, _root_.sum_apply,
    ENNReal.toReal_sum fun i _ => by
      rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp i)]
  by_cases h : i ∈ A <;> simp [h]

/-- (helper) Weights that sum to one give a probability. -/
theorem weights_prob {S : Type*} [Fintype S] [MeasurableSpace S] (p : S → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) : IsProbabilityMeasure (weights p) := by
  refine ⟨?_⟩
  rw [weights, _root_.sum_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hp i, h1, ENNReal.ofReal_one]

/-- **A release is charged whole, at the release.** A sign shows before the first round whether the release is harmful
(`B`, of chance `π`). Where it is, the lineage serves, its harm `E₁` comes with chance `L / π`, and the ledger is
charged `π` times that, which is `L`; where it is not, other work brings a harm `E₂` with chance `L`, and the ledger is
charged `L`. Every path charges `L`, and a harm comes with chance `(2 − π) L`, above `L`. In
`Veil.ReleaseCharge.one_ledger_for_events` the premise that fails is the one on the chance of `E₁` given what has been
observed when the charge is entered: after the sign it is `L / π` and not `L`. -/
theorem installments_not_enough (L π : ℝ) (hL : 0 < L) (hLπ : L ≤ π) (hπ1 : π < 1) :
    ∃ (μ : Measure (Fin 4)) (B E₁ E₂ : Set (Fin 4)), IsProbabilityMeasure μ ∧ E₁ ⊆ B ∧ E₂ ⊆ Bᶜ ∧ μ.real B = π ∧
      μ.real E₁ = L / π * μ.real B ∧ μ.real E₂ = L * μ.real Bᶜ ∧ π * (L / π) = L ∧
      μ.real (E₁ ∪ E₂) = (2 - π) * L ∧ L < (2 - π) * L := by
  have hπ0 : 0 < π := hL.trans_le hLπ
  set p : Fin 4 → ℝ := ![L, π - L, (1 - π) * L, (1 - π) * (1 - L)] with hp
  have hp0 : ∀ i, 0 ≤ p i := by
    intro i
    fin_cases i <;> simp [hp]
    · exact hL.le
    · exact hLπ
    · exact mul_nonneg (by linarith) hL.le
    · exact mul_nonneg (by linarith) (by linarith)
  have hp1 : ∑ i, p i = 1 := by simp [hp, Fin.sum_univ_four]; ring
  refine ⟨weights p, {0, 1}, {0}, {2}, weights_prob p hp0 hp1, by simp, by simp, ?_, ?_, ?_,
    mul_div_cancel₀ L hπ0.ne', ?_, by nlinarith⟩
  · rw [weights_real p hp0]; simp [hp, Fin.sum_univ_four]
  · rw [weights_real p hp0, weights_real p hp0]; simp [hp, Fin.sum_univ_four, hπ0.ne']
  · rw [weights_real p hp0, weights_real p hp0]; simp [hp, Fin.sum_univ_four]; ring
  · rw [weights_real p hp0]; simp [hp, Fin.sum_univ_four]; ring

/-- **The charge `π Γ` is attained.** For any charges `c t ≥ 0` of finitely many rounds with sum `Γ ≤ 1` there are a
release that is harmful with chance `π` and harms `K t`, disjoint and each of chance `c t` given that it is, so that
some harm comes with chance `π Γ`: on the premises of `Veil.ReleaseCharge.one_release` nothing smaller is safe. (The
bottleneck does not see these harms, so each round's certificate holds given what it has observed.) -/
theorem disjoint_harms_attain (T : ℕ) (c : Fin T → ℝ) (hc : ∀ t, 0 ≤ c t) (hΓ : ∑ t, c t ≤ 1) (π : ℝ)
    (hπ : π ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S) (B : Set S) (K : Fin T → Set S), IsProbabilityMeasure μ ∧
      (∀ t, MeasurableSet (K t)) ∧ (∀ t, K t ⊆ B) ∧ μ.real B = π ∧ (∀ t, μ.real (K t) = c t * μ.real B) ∧
      μ.real (⋃ t, K t) = π * ∑ t, c t := by
  classical
  let _ : MeasurableSpace (Option (Option (Fin T))) := ⊤
  set p : Option (Option (Fin T)) → ℝ := fun o => o.elim (1 - π) fun o => o.elim (π * (1 - ∑ t, c t)) fun t => π * c t
    with hp
  have hp0 : ∀ i, 0 ≤ p i := by
    rintro (_ | _ | t)
    · simp only [hp, Option.elim]; linarith [hπ.2]
    · simp only [hp, Option.elim]; exact mul_nonneg hπ.1 (by linarith)
    · simp only [hp, Option.elim]; exact mul_nonneg hπ.1 (hc t)
  have hp1 : ∑ i, p i = 1 := by
    simp only [hp, Fintype.sum_option, Option.elim, ← mul_sum]; ring
  have : MeasurableSingletonClass (Option (Option (Fin T))) := ⟨fun _ => trivial⟩
  have hB : (weights p).real {o | o ≠ none} = π := by
    rw [weights_real p hp0]; simp [hp, Fintype.sum_option, ← mul_sum]; ring
  refine ⟨_, inferInstance, weights p, {o | o ≠ none}, fun t => {some (some t)}, weights_prob p hp0 hp1,
    fun t => trivial, fun t => by simp, hB, fun t => ?_, ?_⟩
  · rw [hB, weights_real p hp0]; simp [hp]; ring
  · rw [weights_real p hp0]; simp [hp, Fintype.sum_option, ← mul_sum]

/-- **The bound of a catch is attained at `l = 0`.** Independent rounds, in each of which the lineage attempts, harms
with chance `η`, and otherwise is found with chance `ω₀`: the premises of `Veil.ReleaseCharge.catch_ends_it` hold with
equality, and the chance of a harm, ever, is `η / (η + (1 − η) ω₀)`. -/
theorem catch_attained (η ω₀ : unitInterval) (hη : 0 < (η : ℝ)) :
    (∀ t, (rounds ω₀ η)⟦harmIn t|past (Bool × Bool) t⟧ =ᵐ[rounds ω₀ η] fun _ => (η : ℝ)) ∧
      (∀ t, (rounds ω₀ η)⟦blindIn t \ harmIn t|past (Bool × Bool) t⟧ =ᵐ[rounds ω₀ η] fun _ => (1 - η) * (ω₀ : ℝ)) ∧
      rounds ω₀ η {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s, s + 0 < t → ω ∉ blindIn s} =
        ENNReal.ofReal (η / (η + (1 - η) * ω₀) + (0 : ℕ) * η) := by
  have hν : ((coin ω₀).prod (coin η)).real ({p | p.1 = true} \ {p | p.2 = true}) = (1 - η) * ω₀ := by
    have h1 : ({p | p.1 = true} \ {p | p.2 = true} : Set (Bool × Bool)) = {true} ×ˢ {false} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [h1, measureReal_prod_prod, measureReal_def, measureReal_def, coin_true, coin_false,
      ENNReal.toReal_ofReal ω₀.2.1, ENNReal.toReal_ofReal (by linarith [η.2.2])]
    ring
  refine ⟨fun t => rounds_harm ω₀ η t, fun t => ?_, ?_⟩
  · have := cond_past ((coin ω₀).prod (coin η)) ({p | p.1 = true} \ {p | p.2 = true})
      (Set.toFinite _).measurableSet t
    rw [hν] at this
    exact this
  · have h1 : {ω : ℕ → Bool × Bool | ∃ t, ω ∈ harmIn t ∧ ∀ s, s + 0 < t → ω ∉ blindIn s} =
        {ω | ∃ t, ω t ∈ {p : Bool × Bool | p.2 = true} ∧
          ∀ s < t, ω s ∉ ({p | p.2 = true} ∪ ({p | p.1 = true} \ {p | p.2 = true}) : Set (Bool × Bool))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, add_zero, harmIn, blindIn, Set.mem_union, Set.mem_sdiff]
      constructor
      · rintro ⟨t, h2, h3⟩
        have h4 : ∃ t, (ω t).2 = true := ⟨t, h2⟩
        refine ⟨Nat.find h4, Nat.find_spec h4, fun s hs => ?_⟩
        have h5 := Nat.find_min h4 hs
        have h6 := h3 s (hs.trans_le (Nat.find_min' h4 h2))
        tauto
      · rintro ⟨t, h2, h3⟩
        exact ⟨t, h2, fun s hs h4 => h3 s hs (by tauto)⟩
    have h2 := first_value ((coin ω₀).prod (coin η)) {p | p.2 = true}
      ({p | p.2 = true} ∪ ({p | p.1 = true} \ {p | p.2 = true})) (Set.toFinite _).measurableSet
      (Set.toFinite _).measurableSet Set.subset_union_left
    rw [h1]
    refine h2.trans ?_
    rw [measure_union Set.disjoint_sdiff_right (Set.toFinite _).measurableSet, ← ofReal_measureReal,
      ← ofReal_measureReal (s := ({p | p.1 = true} \ {p | p.2 = true} : Set (Bool × Bool))),
      hν, (pair_chance _ _).2.2.1,
      ← ENNReal.ofReal_add η.2.1 (mul_nonneg (by linarith [η.2.2]) ω₀.2.1), ← ENNReal.ofReal_div_of_pos]
    · simp
    · have : 0 ≤ (1 - (η : ℝ)) * ω₀ := mul_nonneg (by linarith [η.2.2]) ω₀.2.1
      linarith

end Veil.ReleaseChargeControls
