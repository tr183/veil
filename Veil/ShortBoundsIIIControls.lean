/-
veil: release 57, controls for Veil.ShortBoundsIII. PROOFS, 23 December 2026.
The statements are those of statements/ShortBoundsIIIControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.ShortBoundsIII
import Veil.TextRemarksControls

/-!
# Veil.ShortBoundsIIIControls: what fails without a premise

Each control drops one premise of `Veil.ShortBoundsIII` and shows its conclusion fail; item 4 is a witness instead.

1. Section S9.13(4): `understated_outside_fails`, outside terms stated too low.
2. Section S9.13(8): `largest_docket_misleads`, one certificate at the largest docket where the error falls.
3. Section S9.13(11): `one_seat_of_two`, where the chance of a draw is not given the draws before it; `too_few_answers`,
   `2 f` answers in place of `2 f + 1`; `late_income`, a fund that collects enough, but late.
4. Section S9.8: `prior_witness`, a law that meets the premises of `ever_after_one_rate`.
5. The three numbers of a round: `refused_share_above_one`, where `f̄_v` is no chance.
-/

open Finset MeasureTheory ProbabilityTheory
open Veil.ShortBoundsIII Veil.TextRemarksControls

namespace Veil.ShortBoundsIIIControls

/-- (helper) One party: the largest entry is the entry. -/
theorem top_one (c : Fin 1 → ℝ) : Veil.topSum 1 c = c 0 := by
  have h1 : c = fun _ => c 0 := by funext i; rw [Subsingleton.elim i 0]
  have h2 := Veil.topSum_const (ι := Fin 1) 1 (c 0) (by simp)
  rw [h1, h2]; simp

/-- **With outside terms stated too low the claim fails (Section S9.13(4)).** One party of demand one, `γ = 1`,
`ῑ = 1/10`, no own hazards. Stated as if no refused work ran outside, refusing all is least. If in truth all of it runs
outside, the true total of that plan is `1`, above `C(D) = 1/10`. -/
theorem understated_outside_fails :
    Judgment.Least (Veil.riskHazard (ι := Fin 1) 1 1 (1 / 10) 0 0 0 1) 1 0 ∧
      Veil.hazard (ι := Fin 1) 1 (1 * (1 / 10)) 0 1 = 1 / 10 ∧
      Veil.riskHazard (ι := Fin 1) 1 1 (1 / 10) 1 0 0 1 0 = 1 := by
  refine ⟨⟨fun p => ⟨le_rfl, zero_le_one⟩, fun e he => ?_⟩, ?_, ?_⟩
  · simp only [Veil.riskHazard, top_one, Pi.zero_apply, zero_mul, mul_zero, add_zero, sum_const_zero, one_mul]
    exact mul_nonneg (by norm_num) (he 0).1
  · simp only [Veil.hazard, top_one, Pi.zero_apply, Pi.one_apply, zero_mul, sum_const_zero]
    norm_num
  · simp only [Veil.riskHazard, top_one, Pi.zero_apply, Pi.one_apply, zero_mul, mul_zero]
    norm_num

/-- **A certificate at the largest docket misleads where the error falls (Section S9.13(8)).** Let a judge err with
chance `1 − y` at a docket of `y ∈ [0, 1]`. At the largest docket the certified value is `0`, and a trial at an empty
docket always ends in a wrongful finding: `J err M = 0`, and the chance is `1`. -/
theorem largest_docket_misleads :
    let err : ℝ → ℝ := fun y => 1 - y
    let μ : Measure Bool := lawOf fun _ => 1 / 2
    let W : Set Bool := Set.univ
    (∀ᵐ ω ∂μ, (μ⟦W|(⊤ : MeasurableSpace Bool)⟧) ω ≤ err 0) ∧ μ.real W = 1 ∧ ((1 : ℕ) : ℝ) * err 1 = 0 := by
  intro err μ W
  have hμ : IsProbabilityMeasure μ := lawOf_prob _ (fun _ => by norm_num) (by norm_num)
  refine ⟨?_, probReal_univ, by simp [err]⟩
  have h1 : (W.indicator fun _ => (1 : ℝ)) = fun _ => 1 := by funext ω; simp [W]
  rw [h1, condExp_const (le_of_eq rfl)]
  exact ae_of_all _ fun ω => by simp [err]

/-- **One seat of two (Section S9.13(11)).** Two seats are drawn, and exactly one of them is captured, each with chance
`q = 1/2`. The second draw's chance is not at most `1/2` given the first, and a captured seat reads the request surely,
above `1 − (1 − q)² = 3/4`. The bound `k q = 1` holds. -/
theorem one_seat_of_two :
    let μ : Measure Bool := lawOf fun _ => 1 / 2
    let C : ℕ → Set Bool := fun i => {ω | ω = decide (i = 0)}
    μ.real (C 0) = 1 / 2 ∧ μ.real (C 1) = 1 / 2 ∧ 1 - (1 - 1 / 2 : ℝ) ^ 2 < μ.real (⋃ i ∈ range 2, C i) := by
  classical
  intro μ C
  have h1 : ∀ (S : Set Bool) [DecidablePred (· ∈ S)],
      μ.real S = (if true ∈ S then 1 / 2 else 0) + if false ∈ S then 1 / 2 else 0 := by
    intro S _
    simp only [μ]
    rw [lawOf_real _ (fun _ => by norm_num), Fintype.sum_bool]
  have h2 : (⋃ i ∈ range 2, C i) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, mem_range, Set.mem_univ, iff_true, C, Set.mem_ofPred_eq]
    cases ω
    · exact ⟨1, by norm_num, by simp⟩
    · exact ⟨0, by norm_num, by simp⟩
  refine ⟨by rw [h1]; norm_num [C], by rw [h1]; norm_num [C], ?_⟩
  rw [h2, h1]; norm_num

/-- **`2 f` answers do not do (Section S9.13(11)).** Of two answers let one be honest, `0`, and one faulty, `−1`, so
`f = 1`. The second largest answer is `−1`: at most one answer is above it, and two are at least it. No honest answer is
at most it. -/
theorem too_few_answers :
    let v : Fin 2 → ℝ := ![0, -1]
    let faulty : Finset (Fin 2) := {1}
    faulty.card ≤ 1 ∧ (univ.filter fun i => -1 < v i).card ≤ 1 ∧ 1 + 1 ≤ (univ.filter fun i => -1 ≤ v i).card ∧
      ¬∃ i, i ∉ faulty ∧ v i ≤ -1 := by
  intro v faulty
  have h1 : (univ.filter fun i => -1 < v i) = {0} := by
    ext i; fin_cases i <;> simp [v]
  have h2 : (univ.filter fun i => -1 ≤ v i) = univ := by
    ext i; fin_cases i <;> simp [v]
  refine ⟨by simp [faulty], by rw [h1]; simp, by rw [h2]; simp, ?_⟩
  rintro ⟨i, h3, h4⟩
  fin_cases i
  · norm_num [v] at h4
  · simp [faulty] at h3

/-- **Enough in all, but late (Section S9.13(11)).** One remedy of `1` is due at time `0`, and the fund can have
collected `0` by then and `1` by time `1`. By time `1` it covers what fell due, and no way of paying meets the deadline:
the condition is needed at every deadline, not at the end alone. -/
theorem late_income :
    let K : ℕ → ℝ := fun t => if t = 0 then 0 else 1
    Monotone K ∧ ∑ _i : Fin 1, (1 : ℝ) ≤ K 1 ∧
      ¬∃ s : Fin 1 → ℕ, (∀ i, s i ≤ 0) ∧ ∀ t, ∑ i with s i ≤ t, (1 : ℝ) ≤ K t := by
  intro K
  refine ⟨fun a b hab => ?_, by simp [K], ?_⟩
  · by_cases ha : a = 0
    · by_cases hb : b = 0 <;> simp [K, ha, hb]
    · have hb : b ≠ 0 := by omega
      simp [K, ha, hb]
  · rintro ⟨s, h1, h2⟩
    have h3 := h2 0
    have h4 : (univ.filter fun i : Fin 1 => s i ≤ 0) = univ := filter_true_of_mem fun i _ => h1 i
    rw [h4] at h3
    norm_num [K] at h3

/-- **The premises of the prior can be met (Section S9.8).** With chance `1/2` the system cannot fail, and with chance
`1/2` every use fails: `P = 1/2` and `x = 1`. The first `n` uses are all clean with chance `(1 − X)^n` given `X`, for
every `n`. -/
theorem prior_witness :
    let μ : Measure Bool := lawOf fun _ => 1 / 2
    let X : Bool → ℝ := fun b => if b then 1 else 0
    let F : ℕ → Set Bool := fun _ => {true}
    IsProbabilityMeasure μ ∧ μ.real {ω | X ω = 0} = 1 / 2 ∧
      ∀ n, μ⟦noneOf F n|MeasurableSpace.comap X inferInstance⟧ =ᵐ[μ] fun ω => (1 - X ω) ^ n := by
  classical
  intro μ X F
  have hμ : IsProbabilityMeasure μ := lawOf_prob _ (fun _ => by norm_num) (by norm_num)
  refine ⟨hμ, ?_, fun n => ?_⟩
  · simp only [μ]
    rw [lawOf_real _ (fun _ => by norm_num), Fintype.sum_bool]
    norm_num [X]
  · have h1 : ((noneOf F n).indicator fun _ => (1 : ℝ)) = fun ω => (1 - X ω) ^ n := by
      funext ω
      cases ω
      · rw [Set.indicator_of_mem (by simp [noneOf, F])]; simp [X]
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · rw [Set.indicator_of_mem (by simp [noneOf])]; simp
        · rw [Set.indicator_of_notMem fun h => ?_]
          · simp [X, hn.ne']
          · simp only [noneOf, Set.mem_iInter, mem_range] at h
            exact h 0 hn rfl
    have hX : Measurable[MeasurableSpace.comap X inferInstance] X := comap_measurable X
    have h2 : StronglyMeasurable[MeasurableSpace.comap X inferInstance] fun ω => (1 - X ω) ^ n :=
      ((measurable_const.sub hX).pow_const n).stronglyMeasurable
    rw [h1, condExp_of_stronglyMeasurable (measurable_of_finite X).comap_le h2 .of_finite]

/-- **The refused share must be a chance (Section S9.10, the three numbers).** One party with demand and service one,
`γ = 0`, a share of `1` outside, and hazards of `1` inside and outside. At `f̄_v = 2` the exposure outside is `2` and
the round's total is `1`, so `O ≤ H` fails. -/
theorem refused_share_above_one :
    Judgment.assumedHazard (ι := Fin 1) 1 0 0 1 (Judgment.withRefusals 2 1 1 1) 1 1 1 = 1 ∧
      Veil.topSum 1 (fun p : Fin 1 => (0 : ℝ) * ((1 : Fin 1 → ℝ) p * ((1 : Fin 1 → ℝ) p - 0 * (1 : Fin 1 → ℝ) p))) +
        ∑ p : Fin 1, (1 : Fin 1 → ℝ) p * (1 : Fin 1 → ℝ) p * ((1 : Fin 1 → ℝ) p - (1 - 2) * (1 : Fin 1 → ℝ) p) =
          2 := by
  constructor
  · simp only [Judgment.assumedHazard, Judgment.withRefusals, top_one, Pi.one_apply]
    norm_num
  · simp only [top_one, Pi.one_apply]
    norm_num

end Veil.ShortBoundsIIIControls
