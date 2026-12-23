/-
veil: release 55, negative controls for `Veil.Substitution` (Section 12). PROOFS, 22 December 2026.
The statements are those of statements/SubstitutionControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Substitution

/-!
# Veil.SubstitutionControls: negative controls for `Veil.Substitution`

Each control drops a premise of Proposition 12.21: that only admitted work runs, for the bound with no term beyond the
checks; that a call is checked with the stated chance given every past; and that a finding ends the gateway.
-/

open MeasureTheory Finset
open scoped ENNReal
open Veil.Substitution

namespace Veil.SubstitutionControls

/-- (definition) One fair coin. -/
noncomputable def fair : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count

/-- (helper) The chance that the coin shows `b`. -/
theorem fair_eq (b : Bool) : fair {ω | ω = b} = 1 / 2 := by
  have h : {ω : Bool | ω = b} = {b} := rfl
  rw [fair, h, smul_apply, Measure.count_singleton]; simp

/-- **`harm_le_all_checked` needs all that runs to be admitted.** Nothing is admitted, and one unit runs, which escapes
and harms for certain. With the checks at `ι = 0` the bound would be `0`. -/
theorem checked_bound_needs_admission :
    (1 : ℝ) * 0 * amount (fun _ : Unit => 1) ∅ = 0 ∧
      (Measure.dirac ()).real (⋃ u : Unit, {_ω : Unit | u ∈ (univ : Finset Unit)} ∩ Set.univ ∩ Set.univ) = 1 := by
  refine ⟨by ring, ?_⟩
  rw [show (⋃ u : Unit, {_ω : Unit | u ∈ (univ : Finset Unit)} ∩ Set.univ ∩ Set.univ) = Set.univ by ext; simp,
    probReal_univ]

/-- **`life_exposure_le` needs the chance of a check given every past.** One fair coin decides once whether every call is
checked against its own votes. Each call, taken alone, is found with chance `1/2`, and a finding ends the gateway; yet
with chance `1/2` nothing is ever found, and the expected unvoted exposure is infinite, not `2`. -/
theorem life_needs_every_past :
    ∃ up found : ℕ → Set Bool, (∀ n, fair (found n) = 1 / 2) ∧
      (∀ n k, n < k → ∀ ω, ω ∈ up n → ω ∈ found n → ω ∉ up k) ∧
      ∫⁻ ω, ∑' n, (up n).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂fair = ⊤ := by
  let up : ℕ → Set Bool := fun n => if n = 0 then Set.univ else {ω | ω = false}
  refine ⟨up, fun _ => {ω | ω = true}, fun _ => fair_eq true, fun n k hnk ω _ hf hu => ?_, ?_⟩
  · have hk : k ≠ 0 := by omega
    simp only [up, hk, ite_false, Set.mem_ofPred_eq] at hu hf
    rw [hf] at hu; exact absurd hu (by decide)
  · have h1 : ∀ ω : Bool, ω ∈ ({ω | ω = false} : Set Bool) →
        ∑' n, (up n).indicator (fun _ => (1 : ℝ≥0∞)) ω = ⊤ := fun ω hω => by
      have h2 : ∀ n, (up n).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := fun n => by
        refine Set.indicator_of_mem ?_ _
        simp only [up]; split_ifs
        · trivial
        · exact hω
      simp only [h2]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    refine top_le_iff.1 ?_
    calc (⊤ : ℝ≥0∞) = ∫⁻ _ω in {ω : Bool | ω = false}, ⊤ ∂fair := by
          rw [setLIntegral_const, fair_eq, ENNReal.top_mul (by simp)]
      _ ≤ ∫⁻ ω in {ω : Bool | ω = false}, ∑' n, (up n).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂fair :=
          setLIntegral_mono' (by measurability) fun ω hω => (h1 ω hω).ge
      _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **A finding must end the gateway.** Every unvoted call is found for certain, `r = 1`, and the gateway runs on. The
unvoted exposure has no bound. -/
theorem finding_must_end :
    (∀ _n : ℕ, (Measure.dirac ()) (Set.univ : Set Unit) = 1) ∧
      ∫⁻ ω, ∑' _n : ℕ, (Set.univ : Set Unit).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂(Measure.dirac ()) = ⊤ := by
  refine ⟨fun _ => measure_univ, ?_⟩
  simp

end Veil.SubstitutionControls
