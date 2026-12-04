/-
veil: negative controls for `Veil.LeversReferee`. PROOFS, 4 December 2026.
The statements are those of statements/LeversRefereeControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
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
  intro h
  have := h (Ω := Fin (1 + 1)) ![1, 0] 1 (fun i o => decide (o = i)) (fun i => Equiv.swap 0 i)
    (by intro i j o; simp [Equiv.swap_apply_eq_iff]) 1
  simp [aloneWeight, Finset.sum_filter, Fin.sum_univ_two, Fin.forall_fin_two] at this
  all_goals norm_num at this

/-- **Control: `alone_same_of_exchangeable` needs `hswap`.** One outcome of weight `1`, `φ` the identity, only plant `0` passes. -/
theorem alone_same_of_exchangeable_needs_hswap :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool) (φ : Fin (P + 1) → Ω ≃ Ω)
      (hw : ∀ i o, w (φ i o) = w o),
      ∀ i, aloneWeight w pass i = aloneWeight w pass 0 := by
  intro h
  have := h (Ω := Unit) (fun _ => 1) 1 ![fun _ => true, fun _ => false] (fun _ => Equiv.refl Unit)
    (fun _ _ => rfl) 1
  simp [aloneWeight, Finset.sum_filter, Fin.forall_fin_two] at this
  all_goals norm_num at this

/-- **Control: `hold_top_moment_exchangeable` needs `hw`.** The witness of the control on `alone_same_of_exchangeable` without `hw`: `1` against `1/2`. -/
theorem hold_top_moment_exchangeable_needs_hw :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool) (φ : Fin (P + 1) → Ω ≃ Ω)
      (hswap : ∀ i j o, pass j (φ i o) = pass (Equiv.swap 0 i j) o),
      aloneWeight w pass 0 = exactlyOneWeight w pass / (P + 1) := by
  intro h
  have := h (Ω := Fin (1 + 1)) ![1, 0] 1 (fun i o => decide (o = i)) (fun i => Equiv.swap 0 i)
    (by intro i j o; simp [Equiv.swap_apply_eq_iff])
  rw [exactly_eq_sum, Fin.sum_univ_two] at this
  simp [aloneWeight, Finset.sum_filter, Fin.sum_univ_two, Fin.forall_fin_two] at this
  all_goals norm_num at this

/-- **Control: `hold_top_moment_exchangeable` needs `hswap`.** The witness of the control on `alone_same_of_exchangeable` without `hswap`: `1` against `1/2`. -/
theorem hold_top_moment_exchangeable_needs_hswap :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool) (φ : Fin (P + 1) → Ω ≃ Ω)
      (hw : ∀ i o, w (φ i o) = w o),
      aloneWeight w pass 0 = exactlyOneWeight w pass / (P + 1) := by
  intro h
  have := h (Ω := Unit) (fun _ => 1) 1 ![fun _ => true, fun _ => false] (fun _ => Equiv.refl Unit)
    (fun _ _ => rfl)
  rw [exactly_eq_sum, Fin.sum_univ_two] at this
  simp [aloneWeight, Finset.sum_filter, Fin.forall_fin_two] at this
  all_goals norm_num at this

/-- **Control: `hold_top_moment_bound` needs `hsame`.** Two plants, one outcome of weight `1`, only plant `0` passes, `U = 1`: `1` against `1/2`. -/
theorem hold_top_moment_bound_needs_hsame :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool) (U : ℝ)
      (hU : exactlyOneWeight w pass ≤ U),
      aloneWeight w pass 0 ≤ U / (P + 1) := by
  intro h
  have := h (Ω := Unit) (fun _ => 1) 1 ![fun _ => true, fun _ => false] 1
    (by rw [exactly_eq_sum, Fin.sum_univ_two]; simp [aloneWeight, Finset.sum_filter, Fin.forall_fin_two])
  simp [aloneWeight, Finset.sum_filter, Fin.forall_fin_two] at this
  all_goals norm_num at this

/-- **Control: `hold_top_moment_bound` needs `hU`.** One plant that passes at one outcome of weight `1`, `U = 0`. -/
theorem hold_top_moment_bound_needs_hU :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool)
      (hsame : ∀ i, aloneWeight w pass i = aloneWeight w pass 0) (U : ℝ),
      aloneWeight w pass 0 ≤ U / (P + 1) := by
  intro h
  have := h (Ω := Unit) (fun _ => 1) 0 ![fun _ => true] (fun i => by fin_cases i; rfl) 0
  simp [aloneWeight, Finset.sum_filter] at this
  all_goals norm_num at this

/-- **Control: `screening_events` needs `hB`.** One outcome of weight `0`, compromised and passed, `ε = 1`, `B = −1`: the bound is `−1`. -/
theorem screening_events_needs_hB :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (C A : Ω → Prop) (ε B : ℝ) (hC : prob w C ≤ ε) (hpass : prob w
      (fun o => C o ∧ A o) ≤ B * prob w C),
      prob w (fun o => C o ∧ A o) ≤ ε * B := by
  intro h
  have := h (Ω := Unit) (fun _ => 0) (fun _ => True) (fun _ => True) 1 (-1) (by simp [prob]) (by simp [prob])
  simp [prob] at this
  all_goals norm_num at this

/-- **Control: `screening_events` needs `hC`.** One outcome of weight `1`, compromised and passed, `ε = 0`, `B = 1`. -/
theorem screening_events_needs_hC :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (C A : Ω → Prop) (ε B : ℝ) (hB : 0 ≤ B) (hpass : prob w
      (fun o => C o ∧ A o) ≤ B * prob w C),
      prob w (fun o => C o ∧ A o) ≤ ε * B := by
  intro h
  have := h (Ω := Unit) (fun _ => 1) (fun _ => True) (fun _ => True) 0 1 (by norm_num) (by simp [prob])
  simp [prob] at this
  all_goals norm_num at this

/-- **Control: `screening_events` needs `hpass`.** One outcome of weight `1`, compromised and passed, `ε = 1`, `B = 0`. -/
theorem screening_events_needs_hpass :
    ¬ ∀ {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (C A : Ω → Prop) (ε B : ℝ) (hB : 0 ≤ B) (hC : prob w C ≤ ε),
      prob w (fun o => C o ∧ A o) ≤ ε * B := by
  intro h
  have := h (Ω := Unit) (fun _ => 1) (fun _ => True) (fun _ => True) 1 0 (by norm_num) (by simp [prob])
  simp [prob] at this
  all_goals norm_num at this

/-- **Control: `zero_record_one_cause` needs `hδ1`.** `δ = 2`, `N = 1`, `U = −5` everywhere: two records, each term at most `1`, so the rule is valid at level `2`, and `1 − δ = −1 > −5`. -/
theorem zero_record_one_cause_needs_hδ1 :
    ¬ ∀ (δ : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (U : (Fin N → Bool) → ℝ)
      (hvalid : ∀ x : ℝ, 0 < x → x < 1 →
      ∑ r : Fin N → Bool,
        (if U r < x then (if
      (∀ i, r i = true) then x else if (∀ i, r i = false) then 1 - x else 0) else 0) ≤ δ),
      1 - δ ≤ U (fun _ => false) := by
  intro h
  have := h 2 1 one_pos two_pos (fun _ => -5) (by
    intro x hx0 hx1
    refine (Finset.sum_le_card_nsmul _ _ 1 (fun r _ => by split_ifs <;> linarith)).trans ?_
    simp
    all_goals norm_num)
  norm_num at this

/-- **Control: `zero_record_one_cause` needs `hvalid`.** `δ = 1/2`, `N = 1`, `U = 0` everywhere. -/
theorem zero_record_one_cause_needs_hvalid :
    ¬ ∀ (δ : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) (U : (Fin N → Bool) → ℝ),
      1 - δ ≤ U (fun _ => false) := by
  intro h
  have := h (1 / 2) 1 one_pos (by norm_num) (by norm_num) (fun _ => 0)
  norm_num at this

end Veil.LeversRefereeControls
