/-
veil: negative controls for `Veil.GuaranteeStopped`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/GuaranteeStoppedControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.GuaranteeStopped

open scoped BigOperators
open Classical
open Veil.GuaranteeStopped

namespace Veil.GuaranteeStoppedControls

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Veil.GuaranteeStoppedControls
