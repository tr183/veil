/-
veil: release 57, controls for Veil.ShortBoundsIII. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/ShortBoundsIIIControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.ShortBoundsIII
import Veil.TextRemarksControls

/-!
# Veil.ShortBoundsIIIControls: what fails without a premise

Each control drops one premise of `Veil.ShortBoundsIII` and shows its conclusion fail; item 4 is a witness instead.

1. Section S5.13(4): `understated_outside_fails`, outside terms stated too low.
2. Section S5.13(8): `largest_docket_misleads`, one certificate at the largest docket where the error falls.
3. Section S5.13(11): `one_seat_of_two`, where the chance of a draw is not given the draws before it; `too_few_answers`,
   `2 f` answers in place of `2 f + 1`; `late_income`, a fund that collects enough, but late.
4. Section S5.8: `prior_witness`, a law that meets the premises of `ever_after_one_rate`.
5. The three numbers of a round: `refused_share_above_one`, where `f̄_v` is no chance.
-/

open Finset MeasureTheory ProbabilityTheory
open Veil.ShortBoundsIII Veil.TextRemarksControls

namespace Veil.ShortBoundsIIIControls

/-- (helper) One party: the largest entry is the entry. -/
theorem top_one (c : Fin 1 → ℝ) : Veil.topSum 1 c = c 0 := by
  sorry

/-- **With outside terms stated too low the claim fails (Section S5.13(4)).** One party of demand one, `γ = 1`,
`ῑ = 1/10`, no own hazards. Stated as if no refused work ran outside, refusing all is least. If in truth all of it runs
outside, the true total of that plan is `1`, above `C(D) = 1/10`. -/
theorem understated_outside_fails :
    Judgment.Least (Veil.riskHazard (ι := Fin 1) 1 1 (1 / 10) 0 0 0 1) 1 0 ∧
      Veil.hazard (ι := Fin 1) 1 (1 * (1 / 10)) 0 1 = 1 / 10 ∧
      Veil.riskHazard (ι := Fin 1) 1 1 (1 / 10) 1 0 0 1 0 = 1 := by
  sorry

/-- **A certificate at the largest docket misleads where the error falls (Section S5.13(8)).** Let a judge err with
chance `1 − y` at a docket of `y ∈ [0, 1]`. At the largest docket the certified value is `0`, and a trial at an empty
docket always ends in a wrongful finding: `J err M = 0`, and the chance is `1`. -/
theorem largest_docket_misleads :
    let err : ℝ → ℝ := fun y => 1 - y
    let μ : Measure Bool := lawOf fun _ => 1 / 2
    let W : Set Bool := Set.univ
    (∀ᵐ ω ∂μ, (μ⟦W|(⊤ : MeasurableSpace Bool)⟧) ω ≤ err 0) ∧ μ.real W = 1 ∧ ((1 : ℕ) : ℝ) * err 1 = 0 := by
  sorry

/-- **One seat of two (Section S5.13(11)).** Two seats are drawn, and exactly one of them is captured, each with chance
`q = 1/2`. The second draw's chance is not at most `1/2` given the first, and a captured seat reads the request surely,
above `1 − (1 − q)² = 3/4`. The bound `k q = 1` holds. -/
theorem one_seat_of_two :
    let μ : Measure Bool := lawOf fun _ => 1 / 2
    let C : ℕ → Set Bool := fun i => {ω | ω = decide (i = 0)}
    μ.real (C 0) = 1 / 2 ∧ μ.real (C 1) = 1 / 2 ∧ 1 - (1 - 1 / 2 : ℝ) ^ 2 < μ.real (⋃ i ∈ range 2, C i) := by
  sorry

/-- **`2 f` answers do not do (Section S5.13(11)).** Of two answers let one be honest, `0`, and one faulty, `−1`, so
`f = 1`. The second largest answer is `−1`: at most one answer is above it, and two are at least it. No honest answer is
at most it. -/
theorem too_few_answers :
    let v : Fin 2 → ℝ := ![0, -1]
    let faulty : Finset (Fin 2) := {1}
    faulty.card ≤ 1 ∧ (univ.filter fun i => -1 < v i).card ≤ 1 ∧ 1 + 1 ≤ (univ.filter fun i => -1 ≤ v i).card ∧
      ¬∃ i, i ∉ faulty ∧ v i ≤ -1 := by
  sorry

/-- **Enough in all, but late (Section S5.13(11)).** One remedy of `1` is due at time `0`, and the fund can have
collected `0` by then and `1` by time `1`. By time `1` it covers what fell due, and no way of paying meets the deadline:
the condition is needed at every deadline, not at the end alone. -/
theorem late_income :
    let K : ℕ → ℝ := fun t => if t = 0 then 0 else 1
    Monotone K ∧ ∑ _i : Fin 1, (1 : ℝ) ≤ K 1 ∧
      ¬∃ s : Fin 1 → ℕ, (∀ i, s i ≤ 0) ∧ ∀ t, ∑ i with s i ≤ t, (1 : ℝ) ≤ K t := by
  sorry

/-- **The premises of the prior can be met (Section S5.8).** With chance `1/2` the system cannot fail, and with chance
`1/2` every use fails: `P = 1/2` and `x = 1`. The first `n` uses are all clean with chance `(1 − X)^n` given `X`, for
every `n`. -/
theorem prior_witness :
    let μ : Measure Bool := lawOf fun _ => 1 / 2
    let X : Bool → ℝ := fun b => if b then 1 else 0
    let F : ℕ → Set Bool := fun _ => {true}
    IsProbabilityMeasure μ ∧ μ.real {ω | X ω = 0} = 1 / 2 ∧
      ∀ n, μ⟦noneOf F n|MeasurableSpace.comap X inferInstance⟧ =ᵐ[μ] fun ω => (1 - X ω) ^ n := by
  sorry

/-- **The refused share must be a chance (Section S5.10, the three numbers).** One party with demand and service one,
`γ = 0`, a share of `1` outside, and hazards of `1` inside and outside. At `f̄_v = 2` the exposure outside is `2` and
the round's total is `1`, so `O ≤ H` fails. -/
theorem refused_share_above_one :
    Judgment.assumedHazard (ι := Fin 1) 1 0 0 1 (Judgment.withRefusals 2 1 1 1) 1 1 1 = 1 ∧
      Veil.topSum 1 (fun p : Fin 1 => (0 : ℝ) * ((1 : Fin 1 → ℝ) p * ((1 : Fin 1 → ℝ) p - 0 * (1 : Fin 1 → ℝ) p))) +
        ∑ p : Fin 1, (1 : Fin 1 → ℝ) p * (1 : Fin 1 → ℝ) p * ((1 : Fin 1 → ℝ) p - (1 - 2) * (1 : Fin 1 → ℝ) p) =
          2 := by
  sorry

end Veil.ShortBoundsIIIControls
