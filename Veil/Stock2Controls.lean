/-
veil: negative controls for `Veil.Stock2`. PROOFS, 5 December 2026.
The statements are those of statements/Stock2Controls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry` and leaving the helper lemmas out. The proofs are checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim or a premise of a statement shown to carry weight
with a counterexample from the paper's examples. Its docstring names the instance.
-/

import Mathlib
import Veil.Stock
import Veil.Stock2

open MeasureTheory
open scoped ENNReal BigOperators

namespace Veil.Stock2Controls

open Veil.Stock Veil.Stock2

/-! ## Controls of Proposition 11.1 (c), (d) and the text after it -/

section Controls

open scoped BigOperators
open Veil.Stock Veil.Stock2

open Veil.Stock Veil.Stock2

/-- (helper) The latent example's landings: round `0`'s increment `1` lands whole in step `3`; every later round's
`1/20` lands at once. -/
noncomputable def latentL (s j : ℕ) : ℝ :=
  if s = 0 then (if j = 3 then 1 else 0) else (if j = s then 1 / 20 else 0)

/-- (helper) The latent example's stock, with recovery exactly `1/20` and the landings of `latentL`. -/
noncomputable def latentS : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - 1 / 20) * latentS t + ∑ s ∈ Finset.range (t + 1), latentL s t

/-- **The gate of Proposition 11.1(a) fails when increments land late (examples/stock_latent.out, part 3).**
`sStar = 1`, `g_hi = 1/10`, `r_lo = 1/20`. Round `0` admits `10`, whose increment `1` lands three steps later; every
later round admits `1/2`, landing at once. The landings meet the register model (`Δ 0 = 3`, `Δ s = 0` otherwise,
within the windows, summing to `g_hi` times what is admitted); the gate of (a), which charges each increment at
admission and lets it decay, has upper stock `1` after every round, so its condition holds in every round; yet the
stock, with recovery exactly `r_lo`, reaches `9141/8000 > 1` after round `4`. -/
theorem naive_gate_latent_overshoots :
    let e : ℕ → ℝ := fun t => if t = 0 then 10 else 1 / 2
    let Δ : ℕ → ℕ := fun s => if s = 0 then 3 else 0
    let U : ℕ → ℝ := fun t => if t = 0 then 0 else 1
    (∀ s j, 0 ≤ latentL s j) ∧ (∀ s j, (j < s ∨ s + Δ s < j) → latentL s j = 0) ∧
    (∀ s, ∑ j ∈ Finset.Icc s (s + Δ s), latentL s j ≤ 1 / 10 * e s) ∧
    (∀ t, U (t + 1) = (1 - 1 / 20) * U t + 1 / 10 * e t) ∧ (∀ t, U t ≤ 1) ∧
    latentS 4 = 9141 / 8000 ∧ (1 : ℝ) < 9141 / 8000 := by
  intro e Δ U
  refine ⟨fun s j => ?_, fun s j h => ?_, fun s => ?_, fun t => ?_, fun t => ?_, ?_, by norm_num⟩
  · unfold latentL; split_ifs <;> norm_num
  · have hΔ : Δ s = if s = 0 then 3 else 0 := rfl
    unfold latentL
    by_cases hs : s = 0
    · rw [hΔ, ite_eq_left hs] at h
      rw [ite_eq_left hs]
      split_ifs with hj
      · omega
      · rfl
    · rw [hΔ, ite_eq_right hs] at h
      rw [ite_eq_right hs]
      split_ifs with hj
      · omega
      · rfl
  · simp only [Δ, e]
    by_cases hs : s = 0
    · subst hs; simp [latentL]
    · simp [hs, latentL]; norm_num
  · simp only [U, e]
    by_cases ht : t = 0
    · subst ht; norm_num
    · simp [ht]; norm_num
  · simp only [U]; split_ifs <;> norm_num
  · simp [latentS, Finset.sum_range_succ, latentL]
    norm_num

/-- **The register gate refuses while the late increment is outstanding (examples/stock_latent.out, part 3).** In
the setting of `naive_gate_latent_overshoots`, with requests `10` (latest step `3`) in round `0` and `1/2` (landing at
once) after, the register gate admits `10` in round `0`, refuses rounds `1`, `2` and `3`, and admits `1/2` in round
`4`; then `U + R` is `1` after round `5`, and (by `register_run_keeps_below`) the stock never exceeds `1`. -/
theorem register_refuses_latent :
    let req : ℕ → ℝ := fun t => if t = 0 then 10 else 1 / 2
    let Δ : ℕ → ℕ := fun s => if s = 0 then 3 else 0
    regAdm (1 / 20) (1 / 10) 1 0 req Δ 0 = 10 ∧ regAdm (1 / 20) (1 / 10) 1 0 req Δ 1 = 0 ∧
    regAdm (1 / 20) (1 / 10) 1 0 req Δ 2 = 0 ∧ regAdm (1 / 20) (1 / 10) 1 0 req Δ 3 = 0 ∧
    regAdm (1 / 20) (1 / 10) 1 0 req Δ 4 = 1 / 2 ∧
    regU (1 / 20) (1 / 10) 0 (regAdm (1 / 20) (1 / 10) 1 0 req Δ) Δ 5
      + regR (1 / 10) (regAdm (1 / 20) (1 / 10) 1 0 req Δ) Δ 5 = 1 := by
  intro req Δ
  set a := regAdm (1 / 20) (1 / 10) 1 0 req Δ with ha
  have h0 : a 0 = 10 := by
    rw [ha, regAdm_eq]; simp [regU, regR, req]
  have h1 : a 1 = 0 := by
    rw [ha, regAdm_eq, ← ha]; simp [regU, regR, h0, req, Δ]
  have h2 : a 2 = 0 := by
    rw [ha, regAdm_eq, ← ha]; simp [regU, regR, Finset.sum_range_succ, h0, h1, req, Δ]
  have h3 : a 3 = 0 := by
    rw [ha, regAdm_eq, ← ha]; simp [regU, regR, Finset.sum_range_succ, h0, h1, h2, req, Δ]
  have h4 : a 4 = 1 / 2 := by
    rw [ha, regAdm_eq, ← ha]; simp [regU, regR, Finset.sum_range_succ, h0, h1, h2, h3, req, Δ]; norm_num
  refine ⟨h0, h1, h2, h3, h4, ?_⟩
  simp [regU, regR, Finset.sum_range_succ, h0, h1, h2, h3, h4, Δ]
  norm_num

/-- **The alarm needs the reserve (examples/stock_latent.out, part 1).** `xStar = 1`, `v = 1/10`, `ℓ = 0`: with no
reserve the alarm level is `9/10`. The path `4/5, 9/10, 1` rises by `1/10` a round while exposure runs, starts at
most the alarm level, first exceeds it in round `2`, and the alarm stops exposure at the end of round `2`, in time;
an increment of `1/20` committed before the stop then lands, so after the stop the path rises by `1/20` in all and
reaches `21/20 > 1`. Every premise of `alarm_path_reserve` with `R = 0` holds except the one on what lands after the
stop. -/
theorem alarm_needs_reserve :
    let X : ℕ → ℝ := fun t => if t = 0 then 4 / 5 else if t = 1 then 9 / 10 else if t = 2 then 1 else 21 / 20
    let A : ℕ∞ := 2
    (∀ t : ℕ, (t : ℕ∞) < A → X (t + 1) ≤ X t + 1 / 10) ∧
    X 0 ≤ 1 - 1 / 10 * (((0 : ℕ) : ℝ) + 1) - 0 ∧
    (∀ τ : ℕ, 1 - 1 / 10 * (((0 : ℕ) : ℝ) + 1) - 0 < X τ →
      (∀ s, s < τ → X s ≤ 1 - 1 / 10 * (((0 : ℕ) : ℝ) + 1) - 0) → A ≤ ((τ + 0 : ℕ) : ℕ∞)) ∧
    (∀ s, 2 ≤ s → X s ≤ X 2 + 1 / 20) ∧ (1 : ℝ) < X 3 := by
  intro X A
  refine ⟨fun t ht => ?_, by norm_num [X], fun τ hτ hbef => ?_, fun s hs => ?_, by norm_num [X]⟩
  · have : t < 2 := by exact_mod_cast (show (t : ℕ∞) < 2 from ht)
    interval_cases t <;> norm_num [X]
  · have hτ2 : 2 ≤ τ := by
      by_contra h
      push Not at h
      interval_cases τ <;> norm_num [X] at hτ
    simp only [A, Nat.add_zero]
    exact_mod_cast hτ2
  · simp only [X]
    split_ifs <;> first | omega | contradiction | norm_num

/-- **The reserve closes it (examples/stock_latent.out, part 1).** With the reserve `R = 1/20` the alarm level is
`17/20`; the path `3/4, 17/20, 19/20` stopped at the end of round `2`, with the same `1/20` landing after the stop,
meets every premise of `alarm_path_reserve`, so it never exceeds `1`, and it reaches exactly `1`: the margin is
tight. -/
theorem alarm_reserve_worked :
    let X : ℕ → ℝ := fun t => if t = 0 then 3 / 4 else if t = 1 then 17 / 20 else if t = 2 then 19 / 20 else 1
    (1 : ℝ) - 1 / 10 * (((0 : ℕ) : ℝ) + 1) - 1 / 20 = 17 / 20 ∧ (∀ t, X t ≤ 1) ∧ X 3 = 1 := by
  intro X
  refine ⟨by norm_num, ?_, by norm_num [X]⟩
  refine alarm_path_reserve X 2 (1 / 10) (1 / 20) 1 0 (by norm_num) (by norm_num) (fun t ht => ?_) (fun n hn s hs => ?_)
    (by norm_num [X]) (fun τ hτ hbef => ?_)
  · have : t < 2 := by exact_mod_cast (show (t : ℕ∞) < 2 from ht)
    interval_cases t <;> norm_num [X]
  · have : n = 2 := by exact_mod_cast hn.symm
    subst this
    simp only [X]
    split_ifs <;> first | omega | contradiction | norm_num
  · have hτ2 : 2 ≤ τ := by
      by_contra h
      push Not at h
      interval_cases τ <;> norm_num [X] at hτ
    simp only [Nat.add_zero]
    exact_mod_cast hτ2

/-- **The alarm needs a bound on one round's rise (examples/stock_latent.out, part 2).** `xStar = 1`, `ℓ = 3`,
`ebar = 1/2` and a potency assumed at `1/10` give `v = 1/20` and `x_a = 4/5`; a potency of `3` in the first round
takes the stock from `0` (at most `x_a`) to `3/2 > 1` in one round, before any alarm raised at the end of that round
can act. -/
theorem alarm_needs_potency :
    let S : ℕ → ℝ := fun t => if t = 0 then 0 else 3 / 2
    (1 : ℝ) - 1 / 10 * (1 / 2) * (((3 : ℕ) : ℝ) + 1) = 4 / 5 ∧
    S 1 = (1 - 0) * S 0 + 3 * (1 / 2) ∧ S 0 ≤ 4 / 5 ∧ (1 : ℝ) < S 1 ∧ 1 / 10 * (1 / 2) < S 1 - S 0 := by
  intro S
  norm_num [S]

/-- **The converse of the leaky bucket fails (examples/stock_bucket.out).** `sStar = 1`, `g_hi = 1/10`,
`r_lo = 1/20`, so `r = 1/2` and `b = 10`: the flow `5`, then `11/2` fits that bucket over every interval, yet the gate
run from an empty upper stock admits `5` and refuses the second round, whose upper stock would be `41/40 > 1`. -/
theorem worked_bucket_not_gate :
    let req : ℕ → ℝ := fun t => if t = 1 then 5 else if t = 2 then 11 / 2 else 0
    (5 : ℝ) ≤ 10 + 1 / 2 * 1 ∧ (11 / 2 : ℝ) ≤ 10 + 1 / 2 * 1 ∧ (5 + 11 / 2 : ℝ) ≤ 10 + 1 / 2 * 2 ∧
    gateAdm (1 / 20) (1 / 10) 1 0 req 0 = 5 ∧ gateAdm (1 / 20) (1 / 10) 1 0 req 1 = 0 ∧
    (1 - 1 / 20) * gateU (1 / 20) (1 / 10) 1 0 req 1 + 1 / 10 * req 2 = (41 / 40 : ℝ) := by
  intro req
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · simp [gateAdm, gateU, req]; norm_num
  · simp [gateAdm, gateU, req]; norm_num
  · simp [gateU, req]; norm_num

/-- **All or nothing starves the honest parties (examples/stock_shares.out, part 1).** `sStar = 1`, `g_hi = 1/10`,
`r_lo = 1/20`: ten parties stating `1/25` and one stating `1001/100` request `1041/100` a round together; the gate of
Proposition 11.1, which admits a round's request whole or not at all, admits nothing in every round from an empty
upper stock, which stays `0`. -/
theorem all_or_nothing_starves :
    ∀ t, gateU (1 / 20) (1 / 10) 1 0 (fun _ => 1041 / 100) t = 0 ∧
      gateAdm (1 / 20) (1 / 10) 1 0 (fun _ => 1041 / 100) t = 0 := by
  intro t
  induction t with
  | zero => simp [gateU, gateAdm]; norm_num
  | succ t ih =>
    have hU : gateU (1 / 20) (1 / 10) 1 0 (fun _ => 1041 / 100) (t + 1) = 0 := by
      rw [gateU_succ, ih.1, ih.2]; ring
    refine ⟨hU, ?_⟩
    simp only [gateAdm]
    rw [hU]
    norm_num

end Controls

/-! ## Controls of Proposition 11.5 -/

section MeanControls

open MeasureTheory
open scoped BigOperators

/-- **The inflow bound `c_t ≤ ϱ x*` is needed (control for Proposition 11.5(a)).** With no recovery (`ϱ = 0`) and an
increment `c = 1/2 > ϱ x* = 0` every round, `x* = 1`, the deterministic stock `X_t = (t + 1)/2` (on a one-point
space) is nonnegative, meets the premise `∫_A X_{t+1} ≤ ∫_A ((1 − ϱ) X_t + c)` for every event `A`, and starts at
mean `1/2 ≤ x*`; it reaches `x*` within one round with chance `1`, above the value `3/4` of the bound of part (a). -/
theorem mean_cross_needs_inflow_bound :
    ∃ X : ℕ → Unit → ℝ, (∀ t ω, 0 ≤ X t ω) ∧
      (∀ t (A : Set Unit), ∫ ω in A, X (t + 1) ω ∂(Measure.dirac ()) ≤
        ∫ ω in A, ((1 - 0) * X t ω + 1 / 2) ∂(Measure.dirac ())) ∧
      ∫ ω, X 0 ω ∂(Measure.dirac ()) ≤ 1 ∧
      (Measure.dirac ()).real {ω | ∃ t ≤ 1, (1 : ℝ) ≤ X t ω} = 1 ∧
      1 - (1 - (∫ ω, X 0 ω ∂(Measure.dirac ())) / 1) * ∏ _t ∈ Finset.Icc 1 1, (1 - (1 / 2 : ℝ) / 1) = 3 / 4 := by
  refine ⟨fun t _ => ((t : ℝ) + 1) / 2, fun _ _ => by positivity, fun t A => le_of_eq ?_, ?_, ?_, ?_⟩
  · congr 1; funext ω; push_cast; ring
  · simp; norm_num
  · have h : ∀ ω : Unit, ω ∈ {ω : Unit | ∃ t ≤ 1, (1 : ℝ) ≤ (fun (t : ℕ) (_ : Unit) => ((t : ℝ) + 1) / 2) t ω} :=
      fun ω => ⟨1, le_rfl, by norm_num⟩
    rw [Set.eq_univ_of_forall h]; simp
  · simp; norm_num

end MeanControls

end Veil.Stock2Controls
