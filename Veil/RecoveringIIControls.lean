/-
veil: release 55, negative controls for `Veil.RecoveringII` (Section 11). PROOFS, 22 December 2026.
The statements are those of statements/RecoveringIIControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.RecoveringII

/-!
# Veil.RecoveringIIControls: negative controls for `Veil.RecoveringII`

Each control shows that a premise of a theorem in `Veil.RecoveringII` is needed. Rounds that fail together, by one
coin, may never bring a run of failures; a gate whose working rounds do not bring the level back is passed without two
failures in a row; an effect that outlasts its term breaks the bound on constant work; the metering gate refuses when a
term is longer than the bound it was built for; and headroom that grows at exactly the critical rate is not enough.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
open Veil.RecoveringII

namespace Veil.RecoveringIIControls

/-- (definition) One fair coin. -/
noncomputable def fair : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count

/-- (helper) The chance that the coin shows `b`. -/
theorem fair_eq (b : Bool) : fair {ω | ω = b} = 1 / 2 := by
  have h : {ω : Bool | ω = b} = {b} := rfl
  rw [fair, h, smul_apply, Measure.count_singleton]; simp

/-- **`run_certain` needs independence.** One fair coin decides for all rounds whether the gate fails. It fails in each
round with chance `1/2`; yet with chance `1/2` no failure ever comes, so the wait even for one has no end. -/
theorem run_needs_independence :
    (∀ _t : ℕ, fair {ω | ω = true} = 1 / 2) ∧ fair {ω | waitRun (fun _ => {ω | ω = true}) 1 ω = ⊤} = 1 / 2 := by
  refine ⟨fun _ => fair_eq true, ?_⟩
  have h : {ω : Bool | waitRun (fun _ => {ω | ω = true}) 1 ω = ⊤} = {ω | ω = false} := by
    ext ω
    cases ω
    · simp [waitRun]
    · simp only [Set.mem_ofPred_eq, Bool.true_eq_false, iff_false, ← lt_top_iff_ne_top]
      exact lt_of_le_of_lt (iInf₂_le 0 fun _ _ => rfl) (by simp)
  rw [h, fair_eq]

/-- **`over_needs_run` needs working rounds that bring the level back.** The gate fails in even rounds only, each
failure adds `1`, and in the other rounds nothing recovers. No two failures come in a row; yet the level after `2 n`
rounds is `n`, past every threshold. -/
theorem over_needs_return :
    ∃ X : ℕ → ℝ, X 0 ≤ 0 ∧ (∀ t, Even t → X (t + 1) ≤ X t + 1) ∧ (∀ t : ℕ, ¬ (Even t ∧ Even (t + 1))) ∧
      ∀ n : ℕ, X (2 * n) = n := by
  refine ⟨fun t => ((t + 1) / 2 : ℕ), by simp, fun t ht => ?_, fun t h => ?_, fun n => ?_⟩
  · obtain ⟨m, rfl⟩ := ht
    have h1 : (m + m + 1 + 1) / 2 = m + 1 := by omega
    have h2 : (m + m + 1) / 2 = m := by omega
    simp only [h1, h2]; push_cast; exact le_rfl
  · exact (Nat.even_add_one.1 h.2) h.1
  · have h1 : (2 * n + 1) / 2 = n := by omega
    simp only [h1]

/-- **`constant_work_iff` needs the term enforced.** With the term `D = 1`, `νbar = 1`, and the threshold `1`, constant
work `1` is the most the bound allows. If the effect lasts one round longer than its term, the level in round `1` is
`2`. -/
theorem term_must_be_enforced :
    ∃ y : ℕ → ℕ → ℝ, (∀ s k, 0 ≤ y s k) ∧ (∀ s k, y s k ≤ 1 * 1) ∧ (∀ s k, 1 + 1 ≤ k → y s k = 0) ∧
      (1 : ℝ) ≤ 1 / (1 * (1 : ℕ)) ∧ lvl y 1 = 2 := by
  refine ⟨fun _ k => if k < 2 then 1 else 0, fun s k => ?_, fun s k => ?_, fun s k hk => ?_, by norm_num, ?_⟩
  · simp only; split_ifs <;> norm_num
  · simp only; split_ifs <;> norm_num
  · simp only; rw [ite_eq_right (by omega)]
  · simp only [lvl, sum_range_succ, sum_range_zero]; norm_num

/-- **`gate_never_refuses` needs terms within the bound.** One request of size `1` comes in each round, and the threshold
is `1`, enough for terms of one round. The first request's term is two rounds; so the gate refuses the second. -/
theorem gate_refuses_longer_terms :
    gated 1 id (fun _ => 2) (fun _ => 1) 0 = 1 ∧ gated 1 id (fun _ => 2) (fun _ => 1) 1 = 0 := by
  have h0 : gated 1 id (fun _ => 2) (fun _ => 1) 0 = 1 := by
    rw [gated]; simp
  refine ⟨h0, ?_⟩
  rw [gated]
  simp [h0]

/-- **`headroom_summable` needs a rate above the critical one.** Let failures have chance `1/2` and the headroom at round
`t` take `⌈log₂ t⌉` failures in a row, which is at least `ln t / ln 2`: the rate with `η = 0`. The chances
`2^(-⌈log₂ t⌉)` do not have a finite sum. -/
theorem critical_headroom_not_summable :
    (∀ t : ℕ, 1 ≤ t → Real.log t / Real.log 2 ≤ Nat.clog 2 t) ∧
      ¬ Summable fun t : ℕ => (1 / 2 : ℝ) ^ Nat.clog 2 t := by
  constructor
  · intro t ht
    have h1 : (t : ℝ) ≤ 2 ^ Nat.clog 2 t := by exact_mod_cast Nat.le_pow_clog (by norm_num) t
    have h2 : (0 : ℝ) < t := by exact_mod_cast ht
    rw [div_le_iff₀ (Real.log_pos (by norm_num)), ← Real.log_pow]
    exact Real.log_le_log h2 h1
  · intro hs
    have h1 : Summable fun t : ℕ => (1 / 2 : ℝ) * (1 / ((t : ℝ))) := by
      refine Summable.of_norm_bounded_eventually_nat hs ?_
      filter_upwards [eventually_ge_atTop 2] with t ht
      have h2 : 2 ^ (Nat.clog 2 t).pred < t := Nat.pow_pred_clog_lt_self 2 (by omega)
      have h3 : 0 < Nat.clog 2 t := Nat.clog_pos (by norm_num) (by omega)
      have h4 : 2 ^ Nat.clog 2 t = 2 * 2 ^ (Nat.clog 2 t).pred := by
        rw [← pow_succ', ← Nat.succ_eq_add_one, Nat.succ_pred_eq_of_pos h3]
      have h5 : (2 : ℝ) ^ Nat.clog 2 t ≤ 2 * t := by
        rw [show (2 : ℝ) ^ Nat.clog 2 t = ((2 ^ Nat.clog 2 t : ℕ) : ℝ) by push_cast; rfl, h4]; push_cast
        have : ((2 ^ (Nat.clog 2 t).pred : ℕ) : ℝ) < t := by exact_mod_cast h2
        push_cast at this; linarith
      have h6 : (0 : ℝ) < t := by
        have : 0 < t := by omega
        exact_mod_cast this
      rw [Real.norm_of_nonneg (by positivity), one_div_pow, one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) h5
    exact Real.not_summable_one_div_natCast ((summable_mul_left_iff (by norm_num)).1 h1)

end Veil.RecoveringIIControls
