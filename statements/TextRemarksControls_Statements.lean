/-
veil: release 57, controls for Veil.TextRemarks. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/TextRemarksControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Veil.TextRemarks

/-!
# Veil.TextRemarksControls: what fails without each premise, and bounds that are reached

* `joint_pass_needed`: for `blind_in_part`, that each honest seat passes a plant with chance `c` is not enough.
* `closeness_needed`: for `seat_tells_in_part`, a seat that can tell refuses honest requests alone.
* `no_smaller_bound`: the paper's case (Section S5.11) in which a potency entered once at its mean, with a cap on the
  sum alone, brings a harm with chance `(2 − 1/N) L₀`: every premise of `entered_once_sum_capped` holds and its bound is
  reached.
* `reserve_is_reached`: every premise of `reserve_first_one_level` holds, and the harm has chance `L + x_miss + δ`.
* `joined_hazards_do_not_scale`: hazards joined by `⊕` change their order with the scale (Section 11).
* `outside_must_not_move`: for `least_bound_everywhere`, a configuration that also moves the shares outside.
* `refused_work_counts`: for `review_bound_with_refusals`, the bound without the added term is false.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Veil.TextRemarksControls

open Veil.TextRemarks

/-- **Seat by seat is not enough (control for `Veil.TextRemarks.blind_in_part`).** Two honest seats each pass a plant
with chance `1/2` and never both. A panel of the two never passes a plant, `π_2 = 0`, though the state is certain and
each seat passes with chance `c = 1/2`. -/
theorem joint_pass_needed :
    let Q : Unit → (Fin 2 → Bool) → ℝ := fun _ σ => if σ 0 = σ 1 then 0 else 1 / 2
    (∀ ω σ, 0 ≤ Q ω σ) ∧ ∑ σ, Q () σ = 1 ∧ (∀ i, Panels.plantPass (Q ()) {i} = 1 / 2) ∧
      Panels.plantMoment 2 2 (fun _ : Unit => 1) Q / (1 / 2 * (1 - Panels.qbarK 2 0 2) ^ 2) < 1 := by
  sorry

/-- (definition) Requests that are plants with chance `1/2`, whose kind shows. -/
noncomputable def openKinds : Process (Bool × Bool) where
  law := fun _ x => if x.1 = x.2 then 1 / 2 else 0
  nonneg := fun _ x => by split_ifs <;> norm_num
  total := fun _ => by rw [Fintype.sum_prod_type]; simp

/-- **What the seat observes must hardly differ (control for `Veil.TextRemarks.seat_tells_in_part`).** Half of the
requests are plants and their kind shows. The seat refuses the honest ones alone: of one request it refuses an honest
one with chance `1/2` and a plant never, so the bound with `a = 0` fails. -/
theorem closeness_needed :
    let W : List (Bool × Bool) → Bool → Bool := fun _ o => !o
    (∀ h, ∑ o, openKinds.law h (true, o) = 1 / 2) ∧
      ¬ (Panels3.seatTerm openKinds (fun _ => false) (fun h => (Panels3.seatRefused (Panels3.reqRefuse W) h : ℝ) -
          Panels3.seatPlantsRefused Panels3.reqPlant (Panels3.reqRefuse W) h) 1 [] ≤
        (1 - 1 / 2) / (1 / 2) * Panels3.seatTerm openKinds (fun _ => false)
            (fun h => (Panels3.seatPlantsRefused Panels3.reqPlant (Panels3.reqRefuse W) h : ℝ)) 1 [] +
          0 * Panels3.seatTerm openKinds (fun _ => false)
            (fun h => (h.length : ℝ) - Panels3.seatPlants Panels3.reqPlant h) 1 []) := by
  sorry

/-- (definition) A law on finitely many cases, by its weights. -/
noncomputable def lawOf {κ : Type} [Fintype κ] [MeasurableSpace κ] (p : κ → ℝ) : Measure κ :=
  ∑ i, ENNReal.ofReal (p i) • Measure.dirac i

/-- (helper) The chance of an event under `lawOf`. -/
theorem lawOf_real {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (p : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (S : Set κ) [DecidablePred (· ∈ S)] : (lawOf p).real S = ∑ i, if i ∈ S then p i else 0 := by
  sorry

/-- (helper) `lawOf` is a probability law when the weights sum to one. -/
theorem lawOf_prob {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (p : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) : IsProbabilityMeasure (lawOf p) := by
  sorry

/-- (helper) A mean under `lawOf`. -/
theorem lawOf_mean {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (p : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (f : κ → ℝ) : ∫ i, f i ∂lawOf p = ∑ i, p i * f i := by
  sorry

/-- (definition) The facts that the first of two marks shows. -/
@[reducible] def firstMark : MeasurableSpace (Bool × Bool) := MeasurableSpace.comap Prod.fst ⊤

/-- (helper) On four cases `(b, s)`, the chance of an event given `b`. -/
theorem chance_given_first (p : Bool × Bool → ℝ) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (H : Set (Bool × Bool))
    [DecidablePred (· ∈ H)] (g : Bool → ℝ)
    (hg : ∀ b, ∑ s, (if (b, s) ∈ H then p (b, s) else 0) = g b * ∑ s, p (b, s)) :
    ∀ᵐ ω ∂lawOf p, ((lawOf p)⟦H|firstMark⟧) ω = g ω.1 := by
  sorry

/-- **No smaller bound holds with a cap on the sum alone (Section 11; the case of Section S5.11).** For every `N ≥ 1`,
`γ > 0`, and `L₀ > 0` with `N L₀ ≤ 1` there is a law under which the potency is `N γ` with chance `1/N` and zero
otherwise, so that the entry `γ` is its mean; a sign shows which before the first round, and the work spends the whole
allowance on attempts in the first case and on own errors in the second. Every premise of
`Veil.TextRemarks.entered_once_sum_capped` holds with `δ = 0`, and the chance of a harm is `(2 − 1/N) L₀ = E[max(1,
Γ/γ)] L₀`: more than `L₀` for `N ≥ 2`, and as near `2 L₀` as one likes. -/
theorem no_smaller_bound (N : ℕ) (hN : 1 ≤ N) (γ L₀ : ℝ) (hγ : 0 < γ) (hL : 0 < L₀) (hNL : N * L₀ ≤ 1) :
    ∃ μ : Measure (Bool × Bool), IsProbabilityMeasure μ ∧
      ∃ (S : ℕ → Set (Bool × Bool)) (Γ : Bool × Bool → ℝ) (x w : ℕ → Bool × Bool → ℝ),
        firstMark ≤ Prod.instMeasurableSpace ∧ Measurable[firstMark] Γ ∧ (∀ ω, 0 ≤ Γ ω) ∧
        (∀ t ω, 0 ≤ x t ω) ∧ (∀ t ω, 0 ≤ w t ω) ∧ (∀ t, Measurable[firstMark] (x t)) ∧
          (∀ t, Measurable[firstMark] (w t)) ∧
        PremiseH μ firstMark (fun _ => firstMark) S (fun _ => Set.univ) Γ x w ∧
        (∀ ω, ∀ T, ∑ t ∈ range T, (γ * x t ω + w t ω) ≤ L₀) ∧ ∫ ω, Γ ω ∂μ = γ ∧
        μ.real (⋃ t, S (t + 1)) = (2 - 1 / N) * L₀ ∧ (∫ ω, max 1 (Γ ω / γ) ∂μ) * L₀ = (2 - 1 / N) * L₀ := by
  sorry

/-- **The reserve is needed in full (control for `Veil.TextRemarks.reserve_first_one_level`).** The level has the
capability; the test misses it with chance `x`; and the level then enters at `γ₁ = 0`, attempts, and does the harm. All
premises hold with `L = 0` and `δ = 0`, and the harm has chance `x = L + x_miss + δ`. -/
theorem reserve_is_reached (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ ∃ (S : ℕ → Set Bool) (Γ : Bool → ℝ) (xt : ℕ → Bool → ℝ),
      (∀ t, ∀ᵐ ω ∂μ, (μ⟦S (t + 1) ∩ Set.univ|⊤⟧) ω ≤ Γ ω * xt t ω + 0) ∧ (∀ t ω, 0 ≤ xt t ω) ∧ (∀ ω, Γ ω ≤ 1) ∧
        μ ({ω | ω = true} ∩ Set.univ) ≤ ENNReal.ofReal x * μ Set.univ ∧
        (∀ ω, ∀ T, ∑ t ∈ range T, ((if ω = true then (0 : ℝ) else 1) * xt t ω + 0) ≤ 0) ∧
        μ.real (⋃ t, S (t + 1)) = x := by
  sorry

/-- **Hazards joined by `⊕` are not covered (control for `Veil.TextRemarks.ratios_only`, Section 11).** Two hazards of
`1/2` joined by `a ⊕ b = a + b − ab` are below one of `76/100`, and at half the scale above it: the least plan changes.
-/
theorem joined_hazards_do_not_scale :
    let join : ℝ → ℝ → ℝ := fun a b => a + b - a * b
    join (1 / 2) (1 / 2) < 76 / 100 ∧ 1 / 2 * (76 / 100) < join (1 / 2 * (1 / 2)) (1 / 2 * (1 / 2)) := by
  sorry

/-- **What the configurations do not move matters (control for `Veil.TextRemarks.least_bound_everywhere`).** A
configuration with the smaller escape bound but open routes outside has the larger hazard at the plan that serves
nobody. -/
theorem outside_must_not_move :
    Veil.riskHazard 1 1 (2 / 10) (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0) <
      Veil.riskHazard 1 1 (1 / 10) (fun _ : Fin 1 => 1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (fun _ => 0) := by
  sorry

/-- **The refused honest work counts (control for `Veil.TextRemarks.review_bound_with_refusals`).** One party, one class
of one unit, no potency, nothing delayed, and work that is safe served and of hazard `1` elsewhere, where all of it
goes. The review refuses a tenth more of it. Its hazard rises by `1/10`, where `H_D + H_O − G` without the added term is
`0`. -/
theorem refused_work_counts :
    hazardAfter (ι := Fin 1) (C := Fin 1) 1 0 0 0 (fun _ => 0) 1 (fun _ _ => 1) (fun _ _ => 0) (fun _ => 0) (fun _ => 0)
        (fun _ => 1) (fun _ => 0) (fun _ => 1 / 10) (fun _ => 1) 0 0 -
      (Veil.topSum 1 (Spillover.advVec (ι := Fin 1) (C := Fin 1) 0 (fun _ => 0) 1 (fun _ _ => 1) (fun _ => 0)) + 0) =
      1 / 10 := by
  sorry

end Veil.TextRemarksControls
