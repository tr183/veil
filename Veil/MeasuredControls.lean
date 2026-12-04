/-
veil: negative controls for `Veil.Measured`. PROOFS, 4 December 2026.
The statements are those of statements/MeasuredControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Measured

open scoped BigOperators

namespace Veil.MeasuredControls

open Veil Veil.Measured

noncomputable section

/-- (helper) One party: `Top_1` is its exposure. -/
theorem topSum_unit_one (e : Unit → ℝ) : topSum 1 e = e () := by
  obtain ⟨B, hB, hBe⟩ := exists_topSum_eq 1 e (by simp)
  have hBu : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hB)
  rw [← hBe, hBu]
  simp

/-- (helper) `Top_0` is `0`. -/
theorem topSum_unit_zero (e : Unit → ℝ) : topSum 0 e = 0 := by
  obtain ⟨B, hB, hBe⟩ := exists_topSum_eq 0 e (by simp)
  rw [← hBe, Finset.card_eq_zero.mp hB]
  simp

/-- (helper) One party: `Top_2` is `0` by convention. -/
theorem topSum_unit_two (e : Unit → ℝ) : topSum 2 e = 0 :=
  topSum_of_lt e (by simp)

/-- (helper) The tactic that discharges the premises of the one-round controls on their instances. -/
macro "d1_tac" : tactic => `(tactic| first
  | decide
  | norm_num [Fintype.sum_bool]
  | (intro ω; cases ω <;> norm_num [Fintype.sum_bool])
  | (intro ω p; cases ω <;> norm_num)
  | (intro ω h1; cases ω <;> simp_all)
  | (intro ω p h1; cases ω <;> simp_all)
  | (intro ω p h1 h2; cases ω <;> simp_all)
  | (simp [Fintype.sum_bool]; norm_num))

/-- **Control for `foresight_cover_joint`: `hm_le` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): the adversary's parties outnumber the parties (`m = 2`, one party: `Top_2 = 0`). -/
theorem cover_joint_needs_m_le :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 → ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ γ → 0 ≤ ρk →
      ρk ≤ 1 → (∀ p, 0 ≤ e p) → (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, 0 ≤ att ω p) → (∀ ω p, att ω p ≤ 1) →
      (∀ ω p, 0 ≤ esc ω p) → (∀ ω p, esc ω p ≤ 1) → (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) →
      (∀ ω p, 0 ≤ hm ω p) → (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) → own ≤ ∑ p, u p * e p →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (2) (1) (1 / 2) (0) (1 / 2) (0) (fun _ => 1 / 2) (fun _ => false) (fun _ => true) (fun _ => Finset.univ) (fun _ _ => 1) (fun _ _ => 1 / 2) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `hP0` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): a negative weight (2 and −1; the certificates hold only where the weight is 2). -/
theorem cover_joint_needs_P0 :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → ∑ ω, P ω = 1 → ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ γ →
      0 ≤ ρk → ρk ≤ 1 → (∀ p, 0 ≤ e p) → (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, 0 ≤ att ω p) →
      (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) → (∀ ω p, esc ω p ≤ 1) →
      (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) → (∀ ω p, 0 ≤ hm ω p) →
      (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) → own ≤ ∑ p, u p * e p →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (1) (1) (1 / 2) (0) (1) (0) (fun b => if b then 2 else -1) (fun _ => false) (fun b => b) (fun _ => Finset.univ) (fun _ _ => 1) (fun _ _ => 1 / 2) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `hP1` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): weights that sum to 2. -/
theorem cover_joint_needs_P1 :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ γ →
      0 ≤ ρk → ρk ≤ 1 → (∀ p, 0 ≤ e p) → (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, 0 ≤ att ω p) →
      (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) → (∀ ω p, esc ω p ≤ 1) →
      (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) → (∀ ω p, 0 ≤ hm ω p) →
      (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) → own ≤ ∑ p, u p * e p →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (1) (1) (1 / 2) (0) (1) (0) (fun _ => 1) (fun _ => false) (fun _ => true) (fun _ => Finset.univ) (fun _ _ => 1) (fun _ _ => 1 / 2) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `hs` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): every round blind with `s̄ = 0`. -/
theorem cover_joint_needs_s :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 → 0 ≤ γ → 0 ≤ ρk → ρk ≤ 1 → (∀ p, 0 ≤ e p) →
      (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, 0 ≤ att ω p) → (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) →
      (∀ ω p, esc ω p ≤ 1) → (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) → (∀ ω p, 0 ≤ hm ω p) →
      (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) → own ≤ ∑ p, u p * e p →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (1) (1) (1 / 2) (0) (1) (0) (fun _ => 1 / 2) (fun _ => true) (fun _ => true) (fun _ => Finset.univ) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `hγ` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): `γ = −1` with no certificates and own term 1. -/
theorem cover_joint_needs_gamma :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ ρk → ρk ≤ 1 → (∀ p, 0 ≤ e p) →
      (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, 0 ≤ att ω p) → (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) →
      (∀ ω p, esc ω p ≤ 1) → (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) → (∀ ω p, 0 ≤ hm ω p) →
      (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) → own ≤ ∑ p, u p * e p →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (1) (-1) (1 / 2) (0) (1) (1) (fun _ => 1 / 2) (fun _ => false) (fun _ => false) (fun _ => Finset.univ) (fun _ _ => 1) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ => 1) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `hρ0` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): `ρ̄_k = −1`, `s̄ = 1/2`, the certificates holding exactly in the blind half (`ῑ = 0`). -/
theorem cover_joint_needs_rho0 :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ γ → ρk ≤ 1 → (∀ p, 0 ≤ e p) →
      (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, 0 ≤ att ω p) → (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) →
      (∀ ω p, esc ω p ≤ 1) → (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) → (∀ ω p, 0 ≤ hm ω p) →
      (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) → own ≤ ∑ p, u p * e p →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (1) (1) (-1) (1 / 2) (1 / 2) (0) (fun _ => 1 / 2) (fun b => b) (fun b => b) (fun _ => Finset.univ) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `hρ1` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): `ρ̄_k = s̄ = 2` (`ῑ = 0`) with an escape of chance 1. -/
theorem cover_joint_needs_rho1 :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ γ → 0 ≤ ρk → (∀ p, 0 ≤ e p) →
      (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, 0 ≤ att ω p) → (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) →
      (∀ ω p, esc ω p ≤ 1) → (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) → (∀ ω p, 0 ≤ hm ω p) →
      (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) → own ≤ ∑ p, u p * e p →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (1) (1) (2) (2) (1) (0) (fun _ => 1 / 2) (fun _ => false) (fun _ => true) (fun _ => Finset.univ) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `he` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): a negative exposure (`Top_1 = −1`) with no certificates. -/
theorem cover_joint_needs_e :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ γ → 0 ≤ ρk → ρk ≤ 1 →
      (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, 0 ≤ att ω p) → (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) →
      (∀ ω p, esc ω p ≤ 1) → (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) → (∀ ω p, 0 ≤ hm ω p) →
      (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) → own ≤ ∑ p, u p * e p →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (1) (1) (1 / 2) (0) (0) (0) (fun _ => 1 / 2) (fun _ => false) (fun _ => false) (fun _ => Finset.univ) (fun _ _ => 1) (fun _ _ => 1 / 2) (fun _ _ => 0) (fun _ => 0) (fun _ => -1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `hA` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): the adversary holds a party while `m = 0`. -/
theorem cover_joint_needs_A :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ γ → 0 ≤ ρk → ρk ≤ 1 → (∀ p, 0 ≤ e p) →
      (∀ ω p, 0 ≤ att ω p) → (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) → (∀ ω p, esc ω p ≤ 1) →
      (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) → (∀ ω p, 0 ≤ hm ω p) →
      (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) → own ≤ ∑ p, u p * e p →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (0) (1) (1 / 2) (0) (1 / 2) (0) (fun _ => 1 / 2) (fun _ => false) (fun _ => true) (fun _ => Finset.univ) (fun _ _ => 1) (fun _ _ => 1 / 2) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `hatt1` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): an attempt of chance 2. -/
theorem cover_joint_needs_att1 :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ γ → 0 ≤ ρk → ρk ≤ 1 → (∀ p, 0 ≤ e p) →
      (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, 0 ≤ att ω p) → (∀ ω p, 0 ≤ esc ω p) → (∀ ω p, esc ω p ≤ 1) →
      (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) → (∀ ω p, 0 ≤ hm ω p) →
      (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) → own ≤ ∑ p, u p * e p →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (1) (1) (1 / 2) (0) (1) (0) (fun _ => 1 / 2) (fun _ => false) (fun _ => true) (fun _ => Finset.univ) (fun _ _ => 2) (fun _ _ => 1 / 2) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `hesc1` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): a blind round with an escape of chance 2 (`s̄ = 1`). -/
theorem cover_joint_needs_esc1 :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ γ → 0 ≤ ρk → ρk ≤ 1 → (∀ p, 0 ≤ e p) →
      (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, 0 ≤ att ω p) → (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) →
      (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) → (∀ ω p, 0 ≤ hm ω p) →
      (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) → own ≤ ∑ p, u p * e p →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (1) (1) (1 / 2) (1) (2) (0) (fun _ => 1 / 2) (fun _ => true) (fun _ => true) (fun _ => Finset.univ) (fun _ _ => 1) (fun _ _ => 2) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `hdraw` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): an escape of chance 1 in a round that is not blind. -/
theorem cover_joint_needs_draw :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ γ → 0 ≤ ρk → ρk ≤ 1 → (∀ p, 0 ≤ e p) →
      (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, 0 ≤ att ω p) → (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) →
      (∀ ω p, esc ω p ≤ 1) → (∀ ω p, 0 ≤ hm ω p) → (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) → own ≤ ∑ p, u p * e p →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (1) (1) (1 / 2) (0) (1) (0) (fun _ => 1 / 2) (fun _ => false) (fun _ => true) (fun _ => Finset.univ) (fun _ _ => 1) (fun _ _ => 1) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `hhm` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): an escape that harms with chance 2. -/
theorem cover_joint_needs_hm :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ γ → 0 ≤ ρk → ρk ≤ 1 → (∀ p, 0 ≤ e p) →
      (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, 0 ≤ att ω p) → (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) →
      (∀ ω p, esc ω p ≤ 1) → (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) → (∀ ω p, 0 ≤ hm ω p) →
      own ≤ ∑ p, u p * e p → pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (1) (1) (1 / 2) (0) (1) (0) (fun _ => 1 / 2) (fun _ => false) (fun _ => true) (fun _ => Finset.univ) (fun _ _ => 1) (fun _ _ => 1 / 2) (fun _ _ => 2) (fun _ => 0) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `hown` is needed.** One round, two outcomes (`Bool`), one party (`Unit`): an own term of 1 against `Σ u·e = 0`. -/
theorem cover_joint_needs_own :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ γ → 0 ≤ ρk → ρk ≤ 1 → (∀ p, 0 ≤ e p) →
      (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, 0 ≤ att ω p) → (∀ ω p, att ω p ≤ 1) → (∀ ω p, 0 ≤ esc ω p) →
      (∀ ω p, esc ω p ≤ 1) → (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) → (∀ ω p, 0 ≤ hm ω p) →
      (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (1) (1) (1 / 2) (0) (3 / 2) (1) (fun _ => 1 / 2) (fun _ => false) (fun _ => true) (fun _ => Finset.univ) (fun _ _ => 1) (fun _ _ => 1 / 2) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- **Control for `foresight_cover_joint`: `hatt0` and `hesc0` are needed.** One round, two outcomes (`Bool`), one party (`Unit`): attempt −2 and escape −1 (each of `hatt0`, `hesc0`, `hhm0` is redundant given the other two, so a pair is dropped). -/
theorem cover_joint_needs_att0_esc0 :
    ¬ ∀ (m : ℕ) (γ ρk sbar pS own : ℝ) (P : Bool → ℝ) (blind cert : Bool → Bool) (A : Bool → Finset Unit)
      (att esc hm : Bool → Unit → ℝ) (u e : Unit → ℝ),
      m ≤ Fintype.card Unit → (∀ ω, 0 ≤ P ω) → ∑ ω, P ω = 1 →
      ∑ ω, P ω * (if blind ω && cert ω then 1 else 0) ≤ sbar → 0 ≤ γ → 0 ≤ ρk → ρk ≤ 1 → (∀ p, 0 ≤ e p) →
      (∀ ω, cert ω = true → (A ω).card ≤ m) → (∀ ω p, att ω p ≤ 1) → (∀ ω p, esc ω p ≤ 1) →
      (∀ ω p, cert ω = true → blind ω = false → esc ω p ≤ ρk) → (∀ ω p, 0 ≤ hm ω p) →
      (∀ ω p, cert ω = true → hm ω p ≤ γ * e p) → own ≤ ∑ p, u p * e p →
      pS ≤ ∑ ω, P ω * (if cert ω then ∑ p ∈ A ω, att ω p * esc ω p * hm ω p else 0) + own →
      pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρk)) u e := by
  intro H
  have := H (1) (1) (1 / 2) (0) (2) (0) (fun _ => 1 / 2) (fun _ => false) (fun _ => true) (fun _ => Finset.univ) (fun _ _ => -2) (fun _ _ => -1) (fun _ _ => 1) (fun _ => 0) (fun _ => 1)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
    (by d1_tac)
  norm_num [hazard, topSum_unit_one, topSum_unit_zero, topSum_unit_two, Fintype.sum_bool] at this

/-- (helper) A fair bit each round. -/
def fairProcess : Process Bool where
  law := fun _ _ => 1 / 2
  nonneg := fun _ _ => by norm_num
  total := fun _ => by norm_num [Fintype.sum_bool]

/-- (helper) A bit that is `true` with chance `1/20` each round. -/
def rareProcess : Process Bool where
  law := fun _ x => if x then 1 / 20 else 19 / 20
  nonneg := fun _ x => by split_ifs <;> norm_num
  total := fun _ => by simp [Fintype.sum_bool]; norm_num

/-- (helper) Nothing allotted from nothing leaves nothing. -/
theorem remaining_zero {α : Type} (h : List α) : remaining (0 : ℝ) (fun _ => 0) h = 0 := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [remaining, ih, sub_zero]

/-- **Control for `ledger_joint_cover`: `hG` is needed.** A fair bit each round; the certificates fail at the start
and hold afterward, and the first round always harms. Cover of the joint event holds with `a = 0` (where the
certificates hold, no harm follows), spend holds with `L₀ = 0`, and the harm's chance within one round is `1`. -/
theorem joint_cover_needs_G_start :
    ¬ ∀ (P : Process Bool) (obs : Bool → Unit) (harm : List Bool → Bool → Bool) (G : List Bool → Bool) (L₀ : ℝ)
      (a : List Unit → ℝ),
      (∀ (t : ℕ) (o : List Unit), jointHarm P obs harm G t o ≤ a o * obsMass P obs t o) →
      (∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h) →
      ∀ T : ℕ, harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  intro H
  have := H fairProcess (fun _ => ()) (fun h _ => h.isEmpty) (fun h => !h.isEmpty) 0 (fun _ => 0)
    (fun t o => by
      rw [zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun f _ => ?_)
      cases t with
      | zero => simp
      | succ t => simp [List.ofFn_succ, harmNext])
    (fun h _ => by simp [remaining_zero]) 1
  norm_num [harmWithin, failWithin, fairProcess, Fintype.sum_bool] at this

/-- **Control for `ledger_joint_cover`: `hcover` is needed.** A fair bit each round, the certificates always hold,
the first round always harms; `a = 0` and `L₀ = 0` meet spend and `G` holds at the start. -/
theorem joint_cover_needs_cover :
    ¬ ∀ (P : Process Bool) (obs : Bool → Unit) (harm : List Bool → Bool → Bool) (G : List Bool → Bool) (L₀ : ℝ)
      (a : List Unit → ℝ),
      (∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h) → G [] = true →
      ∀ T : ℕ, harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  intro H
  have := H fairProcess (fun _ => ()) (fun h _ => h.isEmpty) (fun _ => true) 0 (fun _ => 0)
    (fun h _ => by simp [remaining_zero]) rfl 1
  norm_num [harmWithin, failWithin, fairProcess, Fintype.sum_bool] at this

/-- **Control for `ledger_joint_cover`: `hspend` is needed.** A fair bit each round, a harm whenever it comes up
`true`, the certificates always hold; the allotment `1/2` covers every round, and `L₀ = 1/2`. Within two rounds the
harm's chance is `3/4 > 1/2`. -/
theorem joint_cover_needs_spend :
    ¬ ∀ (P : Process Bool) (obs : Bool → Unit) (harm : List Bool → Bool → Bool) (G : List Bool → Bool) (L₀ : ℝ)
      (a : List Unit → ℝ),
      (∀ (t : ℕ) (o : List Unit), jointHarm P obs harm G t o ≤ a o * obsMass P obs t o) → G [] = true →
      ∀ T : ℕ, harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  intro H
  have hn : ∀ h, harmNext fairProcess (fun _ x => x) h = 1 / 2 := fun h => by
    simp [harmNext, fairProcess, Fintype.sum_bool]
  have := H fairProcess (fun _ => ()) (fun _ x => x) (fun _ => true) (1 / 2) (fun _ => 1 / 2)
    (fun t o => by
      simp only [jointHarm, obsMass, hn, Finset.mul_sum, if_true]
      refine le_of_eq (Finset.sum_congr rfl fun f _ => ?_)
      split_ifs <;> ring) rfl 2
  norm_num [harmWithin, failWithin, fairProcess, Fintype.sum_bool] at this

/-- **Control for `foresight_ledger_joint`: `hcap` is needed.** As for `joint_cover_needs_cover`: the certified hazard
`1` (one party, own term `1`, `m = 0`) covers the first round's harm, but the allotment is `0`. -/
theorem ledger_joint_needs_cap :
    ¬ ∀ (P : Process Bool) (obs : Bool → Unit) (harm : List Bool → Bool → Bool) (G : List Bool → Bool) (L₀ : ℝ)
      (a : List Unit → ℝ) (m : ℕ) (γ ρk sbar : ℝ) (u e : List Unit → Unit → ℝ),
      (∀ (t : ℕ) (o : List Unit), jointHarm P obs harm G t o ≤
        hazard m (γ * (sbar + (1 - sbar) * ρk)) (u o) (e o) * obsMass P obs t o) →
      (∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h) → G [] = true →
      ∀ T : ℕ, harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  intro H
  have hn : ∀ h, harmNext fairProcess (fun h _ => h.isEmpty) h ≤ 1 := fun h => by
    unfold harmNext
    calc ∑ x, fairProcess.law h x * (if h.isEmpty then (1 : ℝ) else 0) ≤ ∑ x, fairProcess.law h x * 1 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) (fairProcess.nonneg h x)
      _ = 1 := by simpa using fairProcess.total h
  have := H fairProcess (fun _ => ()) (fun h _ => h.isEmpty) (fun _ => true) 0 (fun _ => 0) 0 0 0 0
    (fun _ _ => 1) (fun _ _ => 1)
    (fun t o => by
      simp only [jointHarm, obsMass, hazard, if_true]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun f _ => ?_
      split_ifs
      · have := mul_le_mul_of_nonneg_left (hn (List.ofFn f)) (mass_nonneg fairProcess (List.ofFn f))
        simp only [Finset.univ_unique, Finset.sum_singleton]
        nlinarith
      · simp)
    (fun h _ => by simp [remaining_zero]) rfl 1
  norm_num [harmWithin, failWithin, fairProcess, Fintype.sum_bool] at this

/-- **Control for `transport_test_valid`: `hδ` is needed.** With `δ = 0`, `1/δ = 0` in Lean and the wealth `1`
crosses it at once. -/
theorem test_needs_delta_pos :
    ¬ ∀ (P : Process Bool) (sel : List Bool → Bool) (lam : List Bool → ℝ) (X : List Bool → Bool → ℝ)
      (x0 δ pistar : ℝ), x0 < 1 → (∀ h x, 0 ≤ X h x) → (∀ h x, X h x ≤ 1) → (∀ h, 0 ≤ lam h) →
      (∀ h, lam h ≤ 1 / (1 - x0)) → (∀ h, sel h = false → lam h = 0) →
      (∀ h, Reach P h → sel h = true → pistar ≤ ∑ x, P.law h x * X h x) → x0 ≤ pistar →
      ∀ n : ℕ, harmWithin P (fun h x => decide (1 / δ ≤ wealth x0 lam X (x :: h))) n [] ≤ δ := by
  intro H
  have := H fairProcess (fun _ => true) (fun _ => 0) (fun _ _ => 1) (1 / 2) 0 1 (by norm_num) (by intros; norm_num)
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num) (by intros; simp_all)
    (by intros; norm_num [fairProcess, Fintype.sum_bool]) (by norm_num) 1
  norm_num [harmWithin, wealth, fairProcess, Fintype.sum_bool] at this

/-- **Control for `transport_test_valid`: `hlam0` is needed.** A bet of `−10` against a rate that is always `1`
(`x₀ = 0`, `π* = 1`): one step multiplies the wealth by `11 ≥ 1/δ = 10`. -/
theorem test_needs_lam_nonneg :
    ¬ ∀ (P : Process Bool) (sel : List Bool → Bool) (lam : List Bool → ℝ) (X : List Bool → Bool → ℝ)
      (x0 δ pistar : ℝ), x0 < 1 → 0 < δ → (∀ h x, 0 ≤ X h x) → (∀ h x, X h x ≤ 1) →
      (∀ h, lam h ≤ 1 / (1 - x0)) → (∀ h, sel h = false → lam h = 0) →
      (∀ h, Reach P h → sel h = true → pistar ≤ ∑ x, P.law h x * X h x) → x0 ≤ pistar →
      ∀ n : ℕ, harmWithin P (fun h x => decide (1 / δ ≤ wealth x0 lam X (x :: h))) n [] ≤ δ := by
  intro H
  have := H fairProcess (fun _ => true) (fun _ => -10) (fun _ _ => 1) 0 (1 / 10) 1 (by norm_num) (by norm_num)
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num) (by intros; simp_all)
    (by intros; norm_num [fairProcess, Fintype.sum_bool]) (by norm_num) 1
  norm_num [harmWithin, wealth, fairProcess, Fintype.sum_bool] at this

/-- **Control for `transport_test_valid`: `hlam1` is needed.** A fair bit as the rate, `x₀ = π* = 1/2`, the bet
`100 > 1/(1 − x₀) = 2`: a `0` multiplies the wealth by `51 ≥ 1/δ = 20`, so it crosses with chance `1/2 > 1/20`. -/
theorem test_needs_lam_le :
    ¬ ∀ (P : Process Bool) (sel : List Bool → Bool) (lam : List Bool → ℝ) (X : List Bool → Bool → ℝ)
      (x0 δ pistar : ℝ), x0 < 1 → 0 < δ → (∀ h x, 0 ≤ X h x) → (∀ h x, X h x ≤ 1) → (∀ h, 0 ≤ lam h) →
      (∀ h, sel h = false → lam h = 0) →
      (∀ h, Reach P h → sel h = true → pistar ≤ ∑ x, P.law h x * X h x) → x0 ≤ pistar →
      ∀ n : ℕ, harmWithin P (fun h x => decide (1 / δ ≤ wealth x0 lam X (x :: h))) n [] ≤ δ := by
  intro H
  have := H fairProcess (fun _ => true) (fun _ => 100) (fun _ x => if x then 1 else 0) (1 / 2) (1 / 20) (1 / 2)
    (by norm_num) (by norm_num) (by intros; split_ifs <;> norm_num) (by intros; split_ifs <;> norm_num)
    (by intros; norm_num) (by intros; simp_all) (by intros; norm_num [fairProcess, Fintype.sum_bool]) (by norm_num) 1
  norm_num [harmWithin, wealth, fairProcess, Fintype.sum_bool] at this

/-- **Control for `transport_test_valid`: `hsel` is needed.** No step is selected, so the transport premise says
nothing; a bet of `2` against a rate that is always `0` (`x₀ = 1/2`) doubles the wealth to `1/δ = 2` at once. -/
theorem test_needs_sel :
    ¬ ∀ (P : Process Bool) (sel : List Bool → Bool) (lam : List Bool → ℝ) (X : List Bool → Bool → ℝ)
      (x0 δ pistar : ℝ), x0 < 1 → 0 < δ → (∀ h x, 0 ≤ X h x) → (∀ h x, X h x ≤ 1) → (∀ h, 0 ≤ lam h) →
      (∀ h, lam h ≤ 1 / (1 - x0)) →
      (∀ h, Reach P h → sel h = true → pistar ≤ ∑ x, P.law h x * X h x) → x0 ≤ pistar →
      ∀ n : ℕ, harmWithin P (fun h x => decide (1 / δ ≤ wealth x0 lam X (x :: h))) n [] ≤ δ := by
  intro H
  have := H fairProcess (fun _ => false) (fun _ => 2) (fun _ _ => 0) (1 / 2) (1 / 2) (1 / 2) (by norm_num)
    (by norm_num) (by intros; norm_num) (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    (by intros; simp_all) (by norm_num) 1
  norm_num [harmWithin, wealth, fairProcess, Fintype.sum_bool] at this

/-- **Control for `transport_test_valid`: `htransport` is needed.** As for `test_needs_sel`, every step selected. -/
theorem test_needs_transport :
    ¬ ∀ (P : Process Bool) (sel : List Bool → Bool) (lam : List Bool → ℝ) (X : List Bool → Bool → ℝ)
      (x0 δ pistar : ℝ), x0 < 1 → 0 < δ → (∀ h x, 0 ≤ X h x) → (∀ h x, X h x ≤ 1) → (∀ h, 0 ≤ lam h) →
      (∀ h, lam h ≤ 1 / (1 - x0)) → (∀ h, sel h = false → lam h = 0) → x0 ≤ pistar →
      ∀ n : ℕ, harmWithin P (fun h x => decide (1 / δ ≤ wealth x0 lam X (x :: h))) n [] ≤ δ := by
  intro H
  have := H fairProcess (fun _ => true) (fun _ => 2) (fun _ _ => 0) (1 / 2) (1 / 2) (1 / 2) (by norm_num)
    (by norm_num) (by intros; norm_num) (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    (by intros; simp_all) (by norm_num) 1
  norm_num [harmWithin, wealth, fairProcess, Fintype.sum_bool] at this

/-- **Control for `transport_test_valid`: `hnull` is needed.** The rate is always `0`, so `π* = 0 < x₀ = 1/2` meets
the transport premise; the test then certifies at once, rightly, which is an error only if `π* ≥ x₀`. -/
theorem test_needs_null :
    ¬ ∀ (P : Process Bool) (sel : List Bool → Bool) (lam : List Bool → ℝ) (X : List Bool → Bool → ℝ)
      (x0 δ pistar : ℝ), x0 < 1 → 0 < δ → (∀ h x, 0 ≤ X h x) → (∀ h x, X h x ≤ 1) → (∀ h, 0 ≤ lam h) →
      (∀ h, lam h ≤ 1 / (1 - x0)) → (∀ h, sel h = false → lam h = 0) →
      (∀ h, Reach P h → sel h = true → pistar ≤ ∑ x, P.law h x * X h x) →
      ∀ n : ℕ, harmWithin P (fun h x => decide (1 / δ ≤ wealth x0 lam X (x :: h))) n [] ≤ δ := by
  intro H
  have := H fairProcess (fun _ => true) (fun _ => 2) (fun _ _ => 0) (1 / 2) (1 / 2) 0 (by norm_num)
    (by norm_num) (by intros; norm_num) (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    (by intros; simp_all) (by intros; simp) 1
  norm_num [harmWithin, wealth, fairProcess, Fintype.sum_bool] at this

/-- **Control for `transport_test_valid`: `hX1` is needed.** The rate is `10` with chance `1/20` and `0` otherwise,
mean `1/2 = x₀ = π*`; with the bet `2` a `0` doubles the wealth to `1/δ = 2`, so the test crosses with chance
`19/20 > 1/2`. -/
theorem test_needs_rate_le_one :
    ¬ ∀ (P : Process Bool) (sel : List Bool → Bool) (lam : List Bool → ℝ) (X : List Bool → Bool → ℝ)
      (x0 δ pistar : ℝ), x0 < 1 → 0 < δ → (∀ h x, 0 ≤ X h x) → (∀ h, 0 ≤ lam h) →
      (∀ h, lam h ≤ 1 / (1 - x0)) → (∀ h, sel h = false → lam h = 0) →
      (∀ h, Reach P h → sel h = true → pistar ≤ ∑ x, P.law h x * X h x) → x0 ≤ pistar →
      ∀ n : ℕ, harmWithin P (fun h x => decide (1 / δ ≤ wealth x0 lam X (x :: h))) n [] ≤ δ := by
  intro H
  have := H rareProcess (fun _ => true) (fun _ => 2) (fun _ x => if x then 10 else 0) (1 / 2) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by intros; split_ifs <;> norm_num) (by intros; norm_num) (by intros; norm_num)
    (by intros; simp_all) (by intros; norm_num [rareProcess, Fintype.sum_bool]) (by norm_num) 1
  norm_num [harmWithin, wealth, rareProcess, Fintype.sum_bool] at this

/-- **Control for `drawn_seats_conservative`: `hP` is needed.** One seat, `k = 1`, one record; the seat would refuse.
The plant of weight `1` has its answer; the plant of weight `−1` has none, so its seat counts as passing: the
estimates' mean is `−1 < 0 = π`. -/
theorem seats_needs_weights :
    ¬ ∀ (P : Bool → ℝ) (rec : Bool → Unit) (seats : Unit → Finset (Fin 1)) (sel : Unit → Bool)
      (pass ans : Bool → Fin 1 → Bool) (π : Unit → ℝ),
      (∀ r, sel r = true → 1 ≤ (seats r).card) →
      (∀ r, sel r = true →
        ∑ K ∈ (seats r).powersetCard 1,
            ∑ ω, P ω * (if rec ω = r ∧ ∀ i ∈ K, pass ω i = true then 1 else 0) =
          ((seats r).card.choose 1 : ℝ) * π r * ∑ ω, P ω * (if rec ω = r then 1 else 0)) →
      ∑ ω, P ω * (if sel (rec ω) then π (rec ω) else 0) ≤
        ∑ ω, P ω * (if sel (rec ω) then
          ((((seats (rec ω)).filter (fun i => pass ω i = true ∨ ans ω i = false)).card.choose 1 : ℕ) : ℝ) /
            (((seats (rec ω)).card.choose 1 : ℕ) : ℝ) else 0) := by
  intro H
  have := H (fun b => if b then 1 else -1) (fun _ => ()) (fun _ => Finset.univ) (fun _ => true)
    (fun _ _ => false) (fun b _ => b) (fun _ => 0) (fun _ _ => by simp)
    (fun _ _ => by simp [Finset.powersetCard_one, Fintype.sum_bool])
  simp [Fintype.sum_bool] at this
  norm_num at this

/-- **Control for `drawn_seats_conservative`: `hsel` is needed.** One seat drawn and `k = 2`: no pair of seats
exists, so `hdraw` holds for any `π` (here `1`), while the estimate is `C(1, 2)/C(1, 2) = 0/0 = 0`. -/
theorem seats_needs_k_le :
    ¬ ∀ (P : Bool → ℝ) (rec : Bool → Unit) (seats : Unit → Finset (Fin 1)) (sel : Unit → Bool)
      (pass ans : Bool → Fin 1 → Bool) (π : Unit → ℝ), (∀ ω, 0 ≤ P ω) →
      (∀ r, sel r = true →
        ∑ K ∈ (seats r).powersetCard 2,
            ∑ ω, P ω * (if rec ω = r ∧ ∀ i ∈ K, pass ω i = true then 1 else 0) =
          ((seats r).card.choose 2 : ℝ) * π r * ∑ ω, P ω * (if rec ω = r then 1 else 0)) →
      ∑ ω, P ω * (if sel (rec ω) then π (rec ω) else 0) ≤
        ∑ ω, P ω * (if sel (rec ω) then
          ((((seats (rec ω)).filter (fun i => pass ω i = true ∨ ans ω i = false)).card.choose 2 : ℕ) : ℝ) /
            (((seats (rec ω)).card.choose 2 : ℕ) : ℝ) else 0) := by
  intro H
  have := H (fun _ => 1 / 2) (fun _ => ()) (fun _ => Finset.univ) (fun _ => true)
    (fun _ _ => true) (fun _ _ => true) (fun _ => 1) (fun _ => by norm_num)
    (fun _ _ => by rw [Finset.powersetCard_eq_empty.2 (by simp)]; simp)
  simp [Fintype.sum_bool] at this
  norm_num at this

/-- **Control for `drawn_seats_conservative`: `hdraw` is needed.** One seat, `k = 1`, which answers and refuses,
with `π = 1`. -/
theorem seats_needs_draw :
    ¬ ∀ (P : Bool → ℝ) (rec : Bool → Unit) (seats : Unit → Finset (Fin 1)) (sel : Unit → Bool)
      (pass ans : Bool → Fin 1 → Bool) (π : Unit → ℝ), (∀ ω, 0 ≤ P ω) →
      (∀ r, sel r = true → 1 ≤ (seats r).card) →
      ∑ ω, P ω * (if sel (rec ω) then π (rec ω) else 0) ≤
        ∑ ω, P ω * (if sel (rec ω) then
          ((((seats (rec ω)).filter (fun i => pass ω i = true ∨ ans ω i = false)).card.choose 1 : ℕ) : ℝ) /
            (((seats (rec ω)).card.choose 1 : ℕ) : ℝ) else 0) := by
  intro H
  have := H (fun _ => 1 / 2) (fun _ => ()) (fun _ => Finset.univ) (fun _ => true)
    (fun _ _ => false) (fun _ _ => true) (fun _ => 1) (fun _ => by norm_num) (fun _ _ => by simp)
  simp [Fintype.sum_bool] at this
  norm_num at this

/-- **Control for `rollout_not_identified`: `hrec` is needed.** If the record is the whole load response, a verdict
read from it says, for every load response, whether the full change lowers the hazard. -/
theorem rollout_needs_rec :
    ∃ (rec : (ℝ → ℝ) → (ℝ → ℝ)) (verdict : (ℝ → ℝ) → Bool), ∀ x : ℝ → ℝ, (∀ l, 0 ≤ x l ∧ x l ≤ 1) →
      (verdict (rec x) = true ↔ rolloutHazard 1 (x (5 / 4)) < rolloutHazard 0 (x 1)) := by
  exact ⟨id, fun x => decide (rolloutHazard 1 (x (5 / 4)) < rolloutHazard 0 (x 1)), fun x _ => by simp⟩

/-- **Control for `unresolved_difference_le`: `hm₁` is needed for the bound to be attained.** With `m₁ = −1` no
`p₁` lies in `[a₁, a₁ + m₁]`. -/
theorem unresolved_needs_nonneg :
    ¬ ∀ (a₀ a₁ m₀ m₁ : ℝ), 0 ≤ m₀ →
      ∃ p₀ p₁ : ℝ, a₀ ≤ p₀ ∧ p₀ ≤ a₀ + m₀ ∧ a₁ ≤ p₁ ∧ p₁ ≤ a₁ + m₁ ∧ p₁ - p₀ = a₁ + m₁ - a₀ := by
  intro H
  obtain ⟨p₀, p₁, -, -, h1, h2, -⟩ := H 0 0 0 (-1) le_rfl
  linarith

/-- **Control for `two_phase_bounds`: `a₂ + v₂ ≤ 1` is needed for the interval to lie inside `[a, a + v]`.** -/
theorem two_phase_needs_sum_le_one :
    ¬ ∀ (a v a₂ v₂ w : ℝ), 0 ≤ v → 0 ≤ a₂ → 0 ≤ w → w ≤ v₂ → a + v * (a₂ + v₂) ≤ a + v := by
  intro H
  have := H 0 1 1 1 0 (by norm_num) (by norm_num) le_rfl (by norm_num)
  norm_num at this

end

end Veil.MeasuredControls
