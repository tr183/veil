/-
veil: negative controls for `Veil.GuaranteeStopped`. PROOFS, 4 December 2026.
The statements are those of statements/GuaranteeStoppedControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.GuaranteeStopped

open scoped BigOperators
open Classical
open Veil.GuaranteeStopped

namespace Veil.GuaranteeStoppedControls

/-- (helper) The process on one outcome. -/
noncomputable def unitP : Process Unit := ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩

/-- (helper) The process on two outcomes of chance `1/2` each. -/
noncomputable def coinP : Process Bool := ⟨fun _ _ => 1 / 2, fun _ _ => by norm_num, fun _ => by norm_num⟩

/-- (helper) If the certificate has held at some history, it held at the start. -/
theorem certHeld_nil {α : Type} (G : List α → Bool) : ∀ h, certHeld G h → G [] = true := by
  intro h
  induction h with
  | nil => exact id
  | cons x h ih => exact fun hh => ih hh.1

/-- (helper) No catches counted along any history. -/
theorem catches_zero {α : Type} : ∀ h : List α, catchesAlong (fun (_ : List α) (_ : α) => (0 : ℝ)) h = 0 := by
  intro h
  induction h with
  | nil => rfl
  | cons x h ih => simp [catchesAlong, ih]

/-- (helper) Nothing allotted from nothing leaves nothing. -/
theorem remaining_zero {α : Type} : ∀ h : List α, remaining 0 (fun _ => 0) h = 0 := by
  intro h
  induction h with
  | nil => rfl
  | cons x h ih => simp [remaining, ih]

/-- **Control: `guarantee_with_removal_stopped` needs `hcover`.** One outcome, a harm of the second kind every round, allotment `0`. -/
theorem guarantee_with_removal_stopped_needs_hcover :
    ¬ ∀ {α : Type} [Fintype α] (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
      (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hnh0 : ∀ h x, 0 ≤ nh h x)
      (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x) (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ)
      (hρ : ∀ t, η t / κ t ≤ ρ)
      (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
      (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀) (hlives : ∀ h x, Reach P
      (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range
      (h.length + 1), lam t),
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
        failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  intro h
  have := h (P := unitP) (harm₁ := fun _ _ => false) (harm₂ := fun _ _ => true) (G := fun _ => true) (L₀ := 0)
    (a := fun _ => 0) (nh := fun _ _ => 0) (nc := fun _ _ => 0) (η := fun _ => 1) (κ := fun _ => 1)
    (lam := fun _ => 0) (ρ := 1) (M₀ := 0) (T := 1)
    (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl) (hnh0 := fun _ _ => le_rfl)
    (hnh1 := fun _ _ hx => absurd hx (by simp)) (hnc0 := fun _ _ => le_rfl) (hκ := fun _ => one_pos)
    (hρ0 := zero_le_one) (hρ := fun _ => by norm_num) (hratio := fun _ _ _ => by simp)
    (hlam := fun _ => le_rfl) (hM₀ := le_rfl) (hlives := fun _ _ _ _ _ => by simp [catches_zero])
  simp [harmWithin, failWithin, unitP] at this
  all_goals norm_num at this

/-- **Control: `guarantee_with_removal_stopped` needs `hspend`.** One outcome, a harm of the second kind every round, allotment `1` from `L₀ = 0`. -/
theorem guarantee_with_removal_stopped_needs_hspend :
    ¬ ∀ {α : Type} [Fintype α] (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
      (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h) (hG : G [] = true)
      (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x)
      (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ) (hρ : ∀ t, η t / κ t ≤ ρ)
      (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
      (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀) (hlives : ∀ h x, Reach P
      (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range
      (h.length + 1), lam t),
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
        failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  intro h
  have := h (P := unitP) (harm₁ := fun _ _ => false) (harm₂ := fun _ _ => true) (G := fun _ => true) (L₀ := 0)
    (a := fun _ => 1) (nh := fun _ _ => 0) (nc := fun _ _ => 0) (η := fun _ => 1) (κ := fun _ => 1)
    (lam := fun _ => 0) (ρ := 1) (M₀ := 0) (T := 1)
    (hcover := fun _ _ _ => by simp [harmNext, unitP]) (hG := rfl) (hnh0 := fun _ _ => le_rfl)
    (hnh1 := fun _ _ hx => absurd hx (by simp)) (hnc0 := fun _ _ => le_rfl) (hκ := fun _ => one_pos)
    (hρ0 := zero_le_one) (hρ := fun _ => by norm_num) (hratio := fun _ _ _ => by simp)
    (hlam := fun _ => le_rfl) (hM₀ := le_rfl) (hlives := fun _ _ _ _ _ => by simp [catches_zero])
  simp [harmWithin, failWithin, unitP] at this
  all_goals norm_num at this

/-- **Control: `guarantee_with_removal_stopped` needs `hG`.** `G` fails at the start and holds after: every premise is asked nowhere; a harm with chance `1`. -/
theorem guarantee_with_removal_stopped_needs_hG :
    ¬ ∀ {α : Type} [Fintype α] (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
      (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hnh0 : ∀ h x, 0 ≤ nh h x)
      (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x) (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ)
      (hρ : ∀ t, η t / κ t ≤ ρ)
      (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
      (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀) (hlives : ∀ h x, Reach P
      (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range
      (h.length + 1), lam t),
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
        failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  intro h
  have := h (P := unitP) (harm₁ := fun _ _ => false) (harm₂ := fun _ _ => true) (G := fun h => decide (h ≠ []))
    (L₀ := 0) (a := fun _ => 0) (nh := fun _ _ => 0) (nc := fun _ _ => 0) (η := fun _ => 1) (κ := fun _ => 1)
    (lam := fun _ => 0) (ρ := 1) (M₀ := 0) (T := 1)
    (hcover := fun h _ hh => absurd (certHeld_nil _ h hh) (by simp))
    (hspend := fun h _ hh => absurd (certHeld_nil _ h hh) (by simp)) (hnh0 := fun _ _ => le_rfl)
    (hnh1 := fun _ _ hx => absurd hx (by simp)) (hnc0 := fun _ _ => le_rfl) (hκ := fun _ => one_pos)
    (hρ0 := zero_le_one) (hρ := fun _ => by norm_num) (hratio := fun _ _ _ => by simp)
    (hlam := fun _ => le_rfl) (hM₀ := le_rfl) (hlives := fun _ _ _ _ _ => by simp [catches_zero])
  simp [harmWithin, failWithin, unitP] at this
  all_goals norm_num at this

/-- **Control: `guarantee_with_removal_stopped` needs `hnh0`.** Two outcomes of chance `1/2`: a harm with `nh = 1`, and `nh = −1` on the other. -/
theorem guarantee_with_removal_stopped_needs_hnh0 :
    ¬ ∀ {α : Type} [Fintype α] (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
      (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true)
      (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x) (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ)
      (hρ : ∀ t, η t / κ t ≤ ρ)
      (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
      (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀) (hlives : ∀ h x, Reach P
      (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range
      (h.length + 1), lam t),
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
        failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  intro h
  have := h (P := coinP) (harm₁ := fun _ x => x) (harm₂ := fun _ _ => false) (G := fun _ => true) (L₀ := 0)
    (a := fun _ => 0) (nh := fun _ x => if x then 1 else -1) (nc := fun _ _ => 0) (η := fun _ => 1)
    (κ := fun _ => 1) (lam := fun _ => 0) (ρ := 1) (M₀ := 0) (T := 1)
    (hcover := fun _ _ _ => by simp [harmNext]) (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl)
    (hnh1 := fun _ x hx => by simp [hx]) (hnc0 := fun _ _ => le_rfl) (hκ := fun _ => one_pos)
    (hρ0 := zero_le_one) (hρ := fun _ => by norm_num) (hratio := fun _ _ _ => by simp [coinP])
    (hlam := fun _ => le_rfl) (hM₀ := le_rfl) (hlives := fun _ _ _ _ _ => by simp [catches_zero])
  simp [harmWithin, failWithin, coinP] at this
  all_goals norm_num at this

/-- **Control: `guarantee_with_removal_stopped` needs `hnh1`.** A harm of the first kind every round counted as `nh = 0`. -/
theorem guarantee_with_removal_stopped_needs_hnh1 :
    ¬ ∀ {α : Type} [Fintype α] (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
      (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hnh0 : ∀ h x, 0 ≤ nh h x)
      (hnc0 : ∀ h x, 0 ≤ nc h x) (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ) (hρ : ∀ t, η t / κ t ≤ ρ)
      (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
      (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀) (hlives : ∀ h x, Reach P
      (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range
      (h.length + 1), lam t),
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
        failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  intro h
  have := h (P := unitP) (harm₁ := fun _ _ => true) (harm₂ := fun _ _ => false) (G := fun _ => true) (L₀ := 0)
    (a := fun _ => 0) (nh := fun _ _ => 0) (nc := fun _ _ => 0) (η := fun _ => 1) (κ := fun _ => 1)
    (lam := fun _ => 0) (ρ := 1) (M₀ := 0) (T := 1)
    (hcover := fun _ _ _ => by simp [harmNext]) (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl)
    (hnh0 := fun _ _ => le_rfl) (hnc0 := fun _ _ => le_rfl) (hκ := fun _ => one_pos)
    (hρ0 := zero_le_one) (hρ := fun _ => by norm_num) (hratio := fun _ _ _ => by simp)
    (hlam := fun _ => le_rfl) (hM₀ := le_rfl) (hlives := fun _ _ _ _ _ => by simp [catches_zero])
  simp [harmWithin, failWithin, unitP] at this
  all_goals norm_num at this

/-- **Control: `guarantee_with_removal_stopped` needs `hnc0`.** `η = −1`, `κ = 1`, `ρ = 0`, catches `nc = −1`, a harm every round. -/
theorem guarantee_with_removal_stopped_needs_hnc0 :
    ¬ ∀ {α : Type} [Fintype α] (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
      (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hnh0 : ∀ h x, 0 ≤ nh h x)
      (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ) (hρ : ∀ t, η t / κ t ≤ ρ)
      (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
      (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀) (hlives : ∀ h x, Reach P
      (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range
      (h.length + 1), lam t),
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
        failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  intro h
  have := h (P := unitP) (harm₁ := fun _ _ => true) (harm₂ := fun _ _ => false) (G := fun _ => true) (L₀ := 0)
    (a := fun _ => 0) (nh := fun _ _ => 1) (nc := fun _ _ => -1) (η := fun _ => -1) (κ := fun _ => 1)
    (lam := fun _ => 0) (ρ := 0) (M₀ := 0) (T := 1)
    (hcover := fun _ _ _ => by simp [harmNext]) (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl)
    (hnh0 := fun _ _ => zero_le_one) (hnh1 := fun _ _ _ => le_rfl) (hκ := fun _ => one_pos)
    (hρ0 := le_rfl) (hρ := fun _ => by norm_num) (hratio := fun _ _ _ => by simp [unitP])
    (hlam := fun _ => le_rfl) (hM₀ := le_rfl) (hlives := by
      intro h x _ _ hT
      have : h = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp [catchesAlong])
  simp [harmWithin, failWithin, unitP] at this
  all_goals norm_num at this

/-- **Control: `guarantee_with_removal_stopped` needs `hκ`.** `κ = η = 0` (so `η/κ = 0` in Lean), a harm every round. -/
theorem guarantee_with_removal_stopped_needs_hκ :
    ¬ ∀ {α : Type} [Fintype α] (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
      (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hnh0 : ∀ h x, 0 ≤ nh h x)
      (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x) (hρ0 : 0 ≤ ρ) (hρ : ∀ t, η t / κ t ≤ ρ)
      (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
      (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀) (hlives : ∀ h x, Reach P
      (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range
      (h.length + 1), lam t),
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
        failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  intro h
  have := h (P := unitP) (harm₁ := fun _ _ => true) (harm₂ := fun _ _ => false) (G := fun _ => true) (L₀ := 0)
    (a := fun _ => 0) (nh := fun _ _ => 1) (nc := fun _ _ => 0) (η := fun _ => 0) (κ := fun _ => 0)
    (lam := fun _ => 0) (ρ := 0) (M₀ := 0) (T := 1)
    (hcover := fun _ _ _ => by simp [harmNext]) (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl)
    (hnh0 := fun _ _ => zero_le_one) (hnh1 := fun _ _ _ => le_rfl) (hnc0 := fun _ _ => le_rfl)
    (hρ0 := le_rfl) (hρ := fun _ => by norm_num) (hratio := fun _ _ _ => by simp)
    (hlam := fun _ => le_rfl) (hM₀ := le_rfl) (hlives := fun _ _ _ _ _ => by simp [catches_zero])
  simp [harmWithin, failWithin, unitP] at this
  all_goals norm_num at this

/-- **Control: `guarantee_with_removal_stopped` needs `hρ0`.** `T = 0`, `η = −1`, `κ = 1`, `ρ = −1`, `M₀ = 1`: the bound is `−1`. -/
theorem guarantee_with_removal_stopped_needs_hρ0 :
    ¬ ∀ {α : Type} [Fintype α] (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
      (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hnh0 : ∀ h x, 0 ≤ nh h x)
      (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x) (hκ : ∀ t, 0 < κ t)
      (hρ : ∀ t, η t / κ t ≤ ρ)
      (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
      (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀) (hlives : ∀ h x, Reach P
      (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range
      (h.length + 1), lam t),
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
        failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  intro h
  have := h (P := unitP) (harm₁ := fun _ _ => false) (harm₂ := fun _ _ => false) (G := fun _ => true) (L₀ := 0)
    (a := fun _ => 0) (nh := fun _ _ => 0) (nc := fun _ _ => 0) (η := fun _ => -1) (κ := fun _ => 1)
    (lam := fun _ => 0) (ρ := -1) (M₀ := 1) (T := 0)
    (hcover := fun _ _ _ => by simp [harmNext]) (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl)
    (hnh0 := fun _ _ => le_rfl) (hnh1 := fun _ _ hx => absurd hx (by simp)) (hnc0 := fun _ _ => le_rfl)
    (hκ := fun _ => one_pos) (hρ := fun _ => by norm_num) (hratio := fun _ _ _ => by simp)
    (hlam := fun _ => le_rfl) (hM₀ := zero_le_one) (hlives := fun _ _ _ _ hT => absurd hT (by omega))
  simp [harmWithin, failWithin] at this
  all_goals norm_num at this

/-- **Control: `guarantee_with_removal_stopped` needs `hρ`.** `η = κ = 1`, `ρ = 0`, one catch and one harm every round, `M₀ = 1`. -/
theorem guarantee_with_removal_stopped_needs_hρ :
    ¬ ∀ {α : Type} [Fintype α] (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
      (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hnh0 : ∀ h x, 0 ≤ nh h x)
      (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x) (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ)
      (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
      (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀) (hlives : ∀ h x, Reach P
      (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range
      (h.length + 1), lam t),
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
        failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  intro h
  have := h (P := unitP) (harm₁ := fun _ _ => true) (harm₂ := fun _ _ => false) (G := fun _ => true) (L₀ := 0)
    (a := fun _ => 0) (nh := fun _ _ => 1) (nc := fun _ _ => 1) (η := fun _ => 1) (κ := fun _ => 1)
    (lam := fun _ => 0) (ρ := 0) (M₀ := 1) (T := 1)
    (hcover := fun _ _ _ => by simp [harmNext]) (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl)
    (hnh0 := fun _ _ => zero_le_one) (hnh1 := fun _ _ _ => le_rfl) (hnc0 := fun _ _ => zero_le_one)
    (hκ := fun _ => one_pos) (hρ0 := le_rfl) (hratio := fun _ _ _ => by simp)
    (hlam := fun _ => le_rfl) (hM₀ := zero_le_one) (hlives := by
      intro h x _ _ hT
      have : h = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp [catchesAlong])
  simp [harmWithin, failWithin, unitP] at this
  all_goals norm_num at this

/-- **Control: `guarantee_with_removal_stopped` needs `hratio`.** A harm every round and no catch. -/
theorem guarantee_with_removal_stopped_needs_hratio :
    ¬ ∀ {α : Type} [Fintype α] (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
      (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hnh0 : ∀ h x, 0 ≤ nh h x)
      (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x) (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ)
      (hρ : ∀ t, η t / κ t ≤ ρ) (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀) (hlives : ∀ h x, Reach P
      (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range
      (h.length + 1), lam t),
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
        failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  intro h
  have := h (P := unitP) (harm₁ := fun _ _ => true) (harm₂ := fun _ _ => false) (G := fun _ => true) (L₀ := 0)
    (a := fun _ => 0) (nh := fun _ _ => 1) (nc := fun _ _ => 0) (η := fun _ => 1) (κ := fun _ => 1)
    (lam := fun _ => 0) (ρ := 1) (M₀ := 0) (T := 1)
    (hcover := fun _ _ _ => by simp [harmNext]) (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl)
    (hnh0 := fun _ _ => zero_le_one) (hnh1 := fun _ _ _ => le_rfl) (hnc0 := fun _ _ => le_rfl)
    (hκ := fun _ => one_pos) (hρ0 := zero_le_one) (hρ := fun _ => by norm_num)
    (hlam := fun _ => le_rfl) (hM₀ := le_rfl) (hlives := fun _ _ _ _ _ => by simp [catches_zero])
  simp [harmWithin, failWithin, unitP] at this
  all_goals norm_num at this

/-- (helper) The process of the control on `λ ≥ 0`: in round one a harm with chance `1/2`, a catch with chance `1/20`
(after which the certificate fails) and nothing with chance `9/20`; afterwards nothing happens. -/
noncomputable def lamP : Process (Fin 3) :=
  ⟨fun h x => if h = [] then ![1 / 2, 1 / 20, 9 / 20] x else ![0, 0, 1] x,
    fun h x => by split_ifs <;> fin_cases x <;> norm_num,
    fun h => by split_ifs <;> simp [Fin.sum_univ_three] <;> norm_num⟩

/-- **Control: `guarantee_with_removal_stopped` needs `hlam`.** `T = 2`, `λ = (1, −1)`, `M₀ = 0`, `η/κ = 10`: round one harms with chance `1/2` and catches with chance `1/20` on the outcome after which `G` fails; harm `1/2` against `1/20`. -/
theorem guarantee_with_removal_stopped_needs_hlam :
    ¬ ∀ {α : Type} [Fintype α] (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
      (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hnh0 : ∀ h x, 0 ≤ nh h x)
      (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x) (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ)
      (hρ : ∀ t, η t / κ t ≤ ρ)
      (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
      (hM₀ : 0 ≤ M₀) (hlives : ∀ h x, Reach P (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc
      (x :: h) ≤ M₀ + ∑ t ∈ Finset.range (h.length + 1), lam t),
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
        failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  intro h
  have := h (P := lamP) (harm₁ := fun h x => decide (h = [] ∧ x = 0)) (harm₂ := fun _ _ => false)
    (G := fun h => decide (h.getLast? ≠ some 1)) (L₀ := 0) (a := fun _ => 0)
    (nh := fun h x => if h = [] ∧ x = 0 then 1 else 0) (nc := fun h x => if h = [] ∧ x = 1 then 1 else 0)
    (η := fun _ => 10) (κ := fun _ => 1) (lam := fun t => if t = 0 then 1 else -1) (ρ := 10) (M₀ := 0) (T := 2)
    (hcover := fun _ _ _ => by simp [harmNext]) (hspend := fun h _ _ => by simp [remaining_zero])
    (hG := by simp) (hnh0 := fun _ _ => by (try dsimp only); split_ifs <;> norm_num)
    (hnh1 := fun _ _ hx => by simp only [decide_eq_true_eq] at hx; simp [hx])
    (hnc0 := fun _ _ => by (try dsimp only); split_ifs <;> norm_num) (hκ := fun _ => one_pos) (hρ0 := by norm_num)
    (hρ := fun _ => by norm_num) (hratio := by
      intro h _ _
      rcases h with _ | ⟨y, h⟩
      · simp [lamP, Fin.sum_univ_three]; norm_num
      · simp)
    (hM₀ := le_rfl) (hlives := by
      intro h x _ hc hT
      rcases h with _ | ⟨y, h⟩
      · simp only [catchesAlong, List.length_nil, zero_add, Finset.sum_range_one]
        (try dsimp only)
        split_ifs <;> norm_num
      · have h0 : h = [] := by
          rcases h with _ | ⟨z, h⟩
          · rfl
          · simp at hT
        subst h0
        have hy : y ≠ 1 := by simpa using hc.2
        simp [catchesAlong, hy, Finset.sum_range_succ])
  simp [harmWithin, failWithin, lamP, Fin.sum_univ_three, Finset.sum_range_succ] at this
  all_goals norm_num at this

/-- **Control: `guarantee_with_removal_stopped` needs `hM₀`.** `T = 0`, `M₀ = −1`, `ρ = 1`: the bound is `−1`. -/
theorem guarantee_with_removal_stopped_needs_hM₀ :
    ¬ ∀ {α : Type} [Fintype α] (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
      (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hnh0 : ∀ h x, 0 ≤ nh h x)
      (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x) (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ)
      (hρ : ∀ t, η t / κ t ≤ ρ)
      (hratio : ∀ h, Reach P h → certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
      (hlam : ∀ t, 0 ≤ lam t) (hlives : ∀ h x, Reach P (x :: h) → certHeld G h → h.length < T →
      catchesAlong nc
      (x :: h) ≤ M₀ + ∑ t ∈ Finset.range (h.length + 1), lam t),
      harmWithin P (fun h x => harm₁ h x || harm₂ h x) T [] ≤
        failWithin P G T [] + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρ + L₀ := by
  intro h
  have := h (P := unitP) (harm₁ := fun _ _ => false) (harm₂ := fun _ _ => false) (G := fun _ => true) (L₀ := 0)
    (a := fun _ => 0) (nh := fun _ _ => 0) (nc := fun _ _ => 0) (η := fun _ => 1) (κ := fun _ => 1)
    (lam := fun _ => 0) (ρ := 1) (M₀ := -1) (T := 0)
    (hcover := fun _ _ _ => by simp [harmNext]) (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl)
    (hnh0 := fun _ _ => le_rfl) (hnh1 := fun _ _ hx => absurd hx (by simp)) (hnc0 := fun _ _ => le_rfl)
    (hκ := fun _ => one_pos) (hρ0 := zero_le_one) (hρ := fun _ => by norm_num) (hratio := fun _ _ _ => by simp)
    (hlam := fun _ => le_rfl) (hlives := fun _ _ _ _ hT => absurd hT (by omega))
  simp [harmWithin, failWithin] at this
  all_goals norm_num at this

/-- **Control: `guarantee_one_identity_per_deposit` needs `hcover`.** One deposit, a harm of the second kind every round, allotment `0`. -/
theorem guarantee_one_identity_per_deposit_needs_hcover :
    ¬ ∀ {α : Type} [Fintype α] {ι : Type} [Fintype ι] (P : Process α) (harm caught : ι → List α → α → Bool)
      (harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (η κ : ℕ → ℝ) (ρ : ℝ) (T : ℕ)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hη : ∀ t, 0 ≤ η t)
      (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ) (hratio : ∀ c h, Reach P h → certHeld G h → forfeited
      (caught c) h = false →
      κ h.length * raceHarmNext P.law (harm c) h ≤ η h.length * raceCatchNext P.law
      (harm c) (caught c) h),
      harmWithin P
          (fun h x => decide (∃ c, forfeited (caught c) h = false ∧ harm c h x = true) || harm₂ h x) T [] ≤
        failWithin P G T [] + (Fintype.card ι : ℝ) * ρ + L₀ := by
  intro h
  have := h (ι := Unit) (P := unitP) (harm := fun _ _ _ => false) (caught := fun _ _ _ => false)
    (harm₂ := fun _ _ => true) (G := fun _ => true) (L₀ := 0) (a := fun _ => 0) (η := fun _ => 0)
    (κ := fun _ => 1) (ρ := 0) (T := 1) (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl)
    (hη := fun _ => le_rfl) (hκ := fun _ => one_pos) (hρ := fun _ => by norm_num)
    (hratio := fun _ _ _ _ _ => by simp [raceHarmNext])
  simp [harmWithin, failWithin, unitP] at this
  all_goals norm_num at this

/-- **Control: `guarantee_one_identity_per_deposit` needs `hspend`.** One deposit, a harm of the second kind every round, allotment `1` from `L₀ = 0`. -/
theorem guarantee_one_identity_per_deposit_needs_hspend :
    ¬ ∀ {α : Type} [Fintype α] {ι : Type} [Fintype ι] (P : Process α) (harm caught : ι → List α → α → Bool)
      (harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (η κ : ℕ → ℝ) (ρ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h) (hG : G [] = true) (hη : ∀ t, 0 ≤ η t)
      (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ) (hratio : ∀ c h, Reach P h → certHeld G h → forfeited
      (caught c) h = false →
      κ h.length * raceHarmNext P.law (harm c) h ≤ η h.length * raceCatchNext P.law
      (harm c) (caught c) h),
      harmWithin P
          (fun h x => decide (∃ c, forfeited (caught c) h = false ∧ harm c h x = true) || harm₂ h x) T [] ≤
        failWithin P G T [] + (Fintype.card ι : ℝ) * ρ + L₀ := by
  intro h
  have := h (ι := Unit) (P := unitP) (harm := fun _ _ _ => false) (caught := fun _ _ _ => false)
    (harm₂ := fun _ _ => true) (G := fun _ => true) (L₀ := 0) (a := fun _ => 1) (η := fun _ => 0)
    (κ := fun _ => 1) (ρ := 0) (T := 1) (hcover := fun _ _ _ => by simp [harmNext, unitP]) (hG := rfl)
    (hη := fun _ => le_rfl) (hκ := fun _ => one_pos) (hρ := fun _ => by norm_num)
    (hratio := fun _ _ _ _ _ => by simp [raceHarmNext])
  simp [harmWithin, failWithin, unitP] at this
  all_goals norm_num at this

/-- **Control: `guarantee_one_identity_per_deposit` needs `hG`.** `G` fails at the start: every premise is asked nowhere; a harm with chance `1`. -/
theorem guarantee_one_identity_per_deposit_needs_hG :
    ¬ ∀ {α : Type} [Fintype α] {ι : Type} [Fintype ι] (P : Process α) (harm caught : ι → List α → α → Bool)
      (harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (η κ : ℕ → ℝ) (ρ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hη : ∀ t, 0 ≤ η t) (hκ : ∀ t, 0 < κ t)
      (hρ : ∀ t, η t / (η t + κ t) ≤ ρ) (hratio : ∀ c h, Reach P h → certHeld G h → forfeited
      (caught c) h = false →
      κ h.length * raceHarmNext P.law (harm c) h ≤ η h.length * raceCatchNext P.law
      (harm c) (caught c) h),
      harmWithin P
          (fun h x => decide (∃ c, forfeited (caught c) h = false ∧ harm c h x = true) || harm₂ h x) T [] ≤
        failWithin P G T [] + (Fintype.card ι : ℝ) * ρ + L₀ := by
  intro h
  have := h (ι := Unit) (P := unitP) (harm := fun _ _ _ => false) (caught := fun _ _ _ => false)
    (harm₂ := fun _ _ => true) (G := fun h => decide (h ≠ [])) (L₀ := 0) (a := fun _ => 0) (η := fun _ => 0)
    (κ := fun _ => 1) (ρ := 0) (T := 1)
    (hcover := fun h _ hh => absurd (certHeld_nil _ h hh) (by simp))
    (hspend := fun h _ hh => absurd (certHeld_nil _ h hh) (by simp))
    (hη := fun _ => le_rfl) (hκ := fun _ => one_pos) (hρ := fun _ => by norm_num)
    (hratio := fun _ _ _ _ _ => by simp [raceHarmNext])
  simp [harmWithin, failWithin, unitP] at this
  all_goals norm_num at this

/-- **Control: `guarantee_one_identity_per_deposit` needs `hη`.** `T = 0`, one deposit, `η = −1/2`, `κ = 1`, `ρ = −1`: the bound is `−1`. -/
theorem guarantee_one_identity_per_deposit_needs_hη :
    ¬ ∀ {α : Type} [Fintype α] {ι : Type} [Fintype ι] (P : Process α) (harm caught : ι → List α → α → Bool)
      (harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (η κ : ℕ → ℝ) (ρ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hκ : ∀ t, 0 < κ t)
      (hρ : ∀ t, η t / (η t + κ t) ≤ ρ) (hratio : ∀ c h, Reach P h → certHeld G h → forfeited
      (caught c) h = false →
      κ h.length * raceHarmNext P.law (harm c) h ≤ η h.length * raceCatchNext P.law
      (harm c) (caught c) h),
      harmWithin P
          (fun h x => decide (∃ c, forfeited (caught c) h = false ∧ harm c h x = true) || harm₂ h x) T [] ≤
        failWithin P G T [] + (Fintype.card ι : ℝ) * ρ + L₀ := by
  intro h
  have := h (ι := Unit) (P := unitP) (harm := fun _ _ _ => false) (caught := fun _ _ _ => false)
    (harm₂ := fun _ _ => false) (G := fun _ => true) (L₀ := 0) (a := fun _ => 0) (η := fun _ => -1 / 2)
    (κ := fun _ => 1) (ρ := -1) (T := 0) (hcover := fun _ _ _ => by simp [harmNext])
    (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl) (hκ := fun _ => one_pos)
    (hρ := fun _ => by norm_num) (hratio := fun _ _ _ _ _ => by simp [raceHarmNext, raceCatchNext])
  simp [harmWithin, failWithin] at this
  all_goals norm_num at this

/-- **Control: `guarantee_one_identity_per_deposit` needs `hκ`.** `κ = η = 0`, one deposit whose identity harms every round. -/
theorem guarantee_one_identity_per_deposit_needs_hκ :
    ¬ ∀ {α : Type} [Fintype α] {ι : Type} [Fintype ι] (P : Process α) (harm caught : ι → List α → α → Bool)
      (harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (η κ : ℕ → ℝ) (ρ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hη : ∀ t, 0 ≤ η t)
      (hρ : ∀ t, η t / (η t + κ t) ≤ ρ) (hratio : ∀ c h, Reach P h → certHeld G h → forfeited
      (caught c) h = false →
      κ h.length * raceHarmNext P.law (harm c) h ≤ η h.length * raceCatchNext P.law
      (harm c) (caught c) h),
      harmWithin P
          (fun h x => decide (∃ c, forfeited (caught c) h = false ∧ harm c h x = true) || harm₂ h x) T [] ≤
        failWithin P G T [] + (Fintype.card ι : ℝ) * ρ + L₀ := by
  intro h
  have := h (ι := Unit) (P := unitP) (harm := fun _ _ _ => true) (caught := fun _ _ _ => false)
    (harm₂ := fun _ _ => false) (G := fun _ => true) (L₀ := 0) (a := fun _ => 0) (η := fun _ => 0)
    (κ := fun _ => 0) (ρ := 0) (T := 1) (hcover := fun _ _ _ => by simp [harmNext])
    (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl) (hη := fun _ => le_rfl)
    (hρ := fun _ => by norm_num) (hratio := fun _ _ _ _ _ => by simp)
  simp [harmWithin, failWithin, unitP, forfeited] at this
  all_goals norm_num at this

/-- **Control: `guarantee_one_identity_per_deposit` needs `hρ`.** `η = κ = 1`, `ρ = 0`; one deposit whose identity harms or is caught with chance `1/2` each. -/
theorem guarantee_one_identity_per_deposit_needs_hρ :
    ¬ ∀ {α : Type} [Fintype α] {ι : Type} [Fintype ι] (P : Process α) (harm caught : ι → List α → α → Bool)
      (harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (η κ : ℕ → ℝ) (ρ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hη : ∀ t, 0 ≤ η t)
      (hκ : ∀ t, 0 < κ t) (hratio : ∀ c h, Reach P h → certHeld G h → forfeited
      (caught c) h = false →
      κ h.length * raceHarmNext P.law (harm c) h ≤ η h.length * raceCatchNext P.law
      (harm c) (caught c) h),
      harmWithin P
          (fun h x => decide (∃ c, forfeited (caught c) h = false ∧ harm c h x = true) || harm₂ h x) T [] ≤
        failWithin P G T [] + (Fintype.card ι : ℝ) * ρ + L₀ := by
  intro h
  have := h (ι := Unit) (P := coinP) (harm := fun _ _ x => x) (caught := fun _ _ x => !x)
    (harm₂ := fun _ _ => false) (G := fun _ => true) (L₀ := 0) (a := fun _ => 0) (η := fun _ => 1)
    (κ := fun _ => 1) (ρ := 0) (T := 1) (hcover := fun _ _ _ => by simp [harmNext])
    (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl) (hη := fun _ => zero_le_one)
    (hκ := fun _ => one_pos) (hratio := fun _ _ _ _ _ => by simp [raceHarmNext, raceCatchNext, coinP])
  simp [harmWithin, failWithin, coinP, forfeited] at this
  all_goals norm_num at this

/-- **Control: `guarantee_one_identity_per_deposit` needs `hratio`.** One deposit whose identity harms every round and is never caught. -/
theorem guarantee_one_identity_per_deposit_needs_hratio :
    ¬ ∀ {α : Type} [Fintype α] {ι : Type} [Fintype ι] (P : Process α) (harm caught : ι → List α → α → Bool)
      (harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (η κ : ℕ → ℝ) (ρ : ℝ) (T : ℕ)
      (hcover : ∀ h, Reach P h → certHeld G h → harmNext P harm₂ h ≤ a h)
      (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (hη : ∀ t, 0 ≤ η t)
      (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ),
      harmWithin P
          (fun h x => decide (∃ c, forfeited (caught c) h = false ∧ harm c h x = true) || harm₂ h x) T [] ≤
        failWithin P G T [] + (Fintype.card ι : ℝ) * ρ + L₀ := by
  intro h
  have := h (ι := Unit) (P := unitP) (harm := fun _ _ _ => true) (caught := fun _ _ _ => false)
    (harm₂ := fun _ _ => false) (G := fun _ => true) (L₀ := 0) (a := fun _ => 0) (η := fun _ => 0)
    (κ := fun _ => 1) (ρ := 0) (T := 1) (hcover := fun _ _ _ => by simp [harmNext])
    (hspend := fun h _ _ => by simp [remaining_zero]) (hG := rfl) (hη := fun _ => le_rfl)
    (hκ := fun _ => one_pos) (hρ := fun _ => by norm_num)
  simp [harmWithin, failWithin, unitP, forfeited] at this
  all_goals norm_num at this

end Veil.GuaranteeStoppedControls
