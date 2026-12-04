/-
veil: negative controls for `Veil.LeversReferee`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/LeversRefereeControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.LeversReferee

open scoped BigOperators NNReal
open Veil.LeversReferee

namespace Veil.LeversRefereeControls

/-- **Control: `alone_same_of_exchangeable` needs `hw`.** Two outcomes, plant `i` passes exactly at outcome `i`, `φ i` the swap of `0` and `i`, weights `1` and `0`: plant `0` passes alone with weight `1`, plant `1` with `0`. -/
theorem alone_same_of_exchangeable_needs_hw :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool) (φ : Fin (P + 1) → Ω ≃ Ω)
      (hswap : ∀ i j o, pass j (φ i o) = pass (Equiv.swap 0 i j) o),
      ∀ i, aloneWeight w pass i = aloneWeight w pass 0 := by
  sorry

/-- **Control: `alone_same_of_exchangeable` needs `hswap`.** One outcome of weight `1`, `φ` the identity, only plant `0` passes. -/
theorem alone_same_of_exchangeable_needs_hswap :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool) (φ : Fin (P + 1) → Ω ≃ Ω)
      (hw : ∀ i o, w (φ i o) = w o),
      ∀ i, aloneWeight w pass i = aloneWeight w pass 0 := by
  sorry

/-- **Control: `hold_top_moment_exchangeable` needs `hw`.** The witness of the control on `alone_same_of_exchangeable` without `hw`: `1` against `1/2`. -/
theorem hold_top_moment_exchangeable_needs_hw :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool) (φ : Fin (P + 1) → Ω ≃ Ω)
      (hswap : ∀ i j o, pass j (φ i o) = pass (Equiv.swap 0 i j) o),
      aloneWeight w pass 0 = exactlyOneWeight w pass / (P + 1) := by
  sorry

/-- **Control: `hold_top_moment_exchangeable` needs `hswap`.** The witness of the control on `alone_same_of_exchangeable` without `hswap`: `1` against `1/2`. -/
theorem hold_top_moment_exchangeable_needs_hswap :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool) (φ : Fin (P + 1) → Ω ≃ Ω)
      (hw : ∀ i o, w (φ i o) = w o),
      aloneWeight w pass 0 = exactlyOneWeight w pass / (P + 1) := by
  sorry

/-- **Control: `hold_top_moment_bound` needs `hsame`.** Two plants, one outcome of weight `1`, only plant `0` passes, `U = 1`: `1` against `1/2`. -/
theorem hold_top_moment_bound_needs_hsame :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool) (U : ℝ)
      (hU : exactlyOneWeight w pass ≤ U),
      aloneWeight w pass 0 ≤ U / (P + 1) := by
  sorry

/-- **Control: `hold_top_moment_bound` needs `hU`.** One plant that passes at one outcome of weight `1`, `U = 0`. -/
theorem hold_top_moment_bound_needs_hU :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool)
      (hsame : ∀ i, aloneWeight w pass i = aloneWeight w pass 0) (U : ℝ),
      aloneWeight w pass 0 ≤ U / (P + 1) := by
  sorry

/-- **Control: `screening_events` needs `hB`.** One outcome of weight `0`, compromised and passed, `ε = 1`, `B = −1`: the bound is `−1`. -/
theorem screening_events_needs_hB :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (C A : Ω → Prop) (ε B : ℝ) (hC : prob w C ≤ ε) (hpass : prob w
      (fun o => C o ∧ A o) ≤ B * prob w C),
      prob w (fun o => C o ∧ A o) ≤ ε * B := by
  sorry

/-- **Control: `screening_events` needs `hC`.** One outcome of weight `1`, compromised and passed, `ε = 0`, `B = 1`. -/
theorem screening_events_needs_hC :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (C A : Ω → Prop) (ε B : ℝ) (hB : 0 ≤ B) (hpass : prob w
      (fun o => C o ∧ A o) ≤ B * prob w C),
      prob w (fun o => C o ∧ A o) ≤ ε * B := by
  sorry

/-- **Control: `screening_events` needs `hpass`.** One outcome of weight `1`, compromised and passed, `ε = 1`, `B = 0`. -/
theorem screening_events_needs_hpass :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (C A : Ω → Prop) (ε B : ℝ) (hB : 0 ≤ B) (hC : prob w C ≤ ε),
      prob w (fun o => C o ∧ A o) ≤ ε * B := by
  sorry

/-- **Control: `zero_record_one_cause` needs `hδ1`.** `δ = 2`, `N = 1`, `U = −5` everywhere: two records, each term at most `1`, so the rule is valid at level `2`, and `1 − δ = −1 > −5`. -/
theorem zero_record_one_cause_needs_hδ1 :
    ¬ ∀ (δ : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (U : (Fin N → Bool) → ℝ)
      (hvalid : ∀ x : ℝ, 0 < x → x < 1 →
      ∑ r : Fin N → Bool,
        (if U r < x then (if
      (∀ i, r i = true) then x else if (∀ i, r i = false) then 1 - x else 0) else 0) ≤ δ),
      1 - δ ≤ U (fun _ => false) := by
  sorry

/-- **Control: `zero_record_one_cause` needs `hvalid`.** `δ = 1/2`, `N = 1`, `U = 0` everywhere. -/
theorem zero_record_one_cause_needs_hvalid :
    ¬ ∀ (δ : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) (U : (Fin N → Bool) → ℝ),
      1 - δ ≤ U (fun _ => false) := by
  sorry

end Veil.LeversRefereeControls
