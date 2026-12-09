/-
veil: release 47, controls for Section 11 ("Limits"). STATEMENTS, 9 December 2026.
Each control is a true statement, the negation of a nearby claim: a concrete instance in which a hypothesis of
a theorem of `Veil.LimitsII` fails and its conclusion fails with it.
-/
import Veil.LimitsII

open scoped BigOperators ENNReal
open MeasureTheory

namespace Veil.LimitsIIControls

open Veil.LimitsII
open Veil.Final (plantLaw)
open Veil.Rest (massOf)

noncomputable section

/-! ## The blind-round floor (Section 11, "The blind-round floor") -/

/-- **Validity at the plants' chance bounds nothing at another chance (control for
`Veil.LimitsII.recognized_plants_confident_error`).** The clean-record certificate from one plant at level `1/2` is
valid when attempts escape as plants do, but when plants escape with chance `0` and the class with chance `1` it is
below the class's chance with certainty, not with chance at most `1/2`. -/
theorem validity_needs_same_chance :
    ¬ ∀ θ ι : ℝ, 0 ≤ θ → θ ≤ 1 → massOf (plantLaw 1 θ) (fun h => cleanCert 1 (1 / 2) h < ι) ≤ 1 / 2 := by
  sorry

/-- **Revealed rounds that are not blind (control for `Veil.LimitsII.realized_floor`).** With two equally likely
rounds, one blind and the other "revealed" but not blind, the blind rounds have chance `1/2` and the revealed `1 · 1/2`,
yet the blind rounds not revealed keep chance `1/2`, not `(1/2)(1 − 1) = 0`. -/
theorem realized_floor_needs_revealed_blind :
    ¬ massOf (fun _ : Bool => (1 / 2 : ℝ)) (fun ω => ω = true ∧ ¬ ω = false) = 1 / 2 * (1 - 1) ∧
      massOf (fun _ : Bool => (1 / 2 : ℝ)) (fun ω => ω = true) = 1 / 2 ∧
      massOf (fun _ : Bool => (1 / 2 : ℝ)) (fun ω => ω = false) = 1 * (1 / 2) ∧
      ¬ (∀ ω : Bool, ω = false → ω = true) := by
  sorry

/-! ## What the bounds estimate (Section 11, "A further premise lies in what the bounds estimate") -/

/-- **Chances that differ before the change are seen (control for `Veil.LimitsII.mimicry_in_time`).** A party that
never harms and one that harms with certainty from the first round give the record of that round different laws. -/
theorem mimicry_needs_agreement :
    let k₁ : (s : ℕ) → (Fin s → Bool) → ℝ := fun _ _ => 0
    let k₂ : (s : ℕ) → (Fin s → Bool) → ℝ := fun _ _ => 1
    ¬ (∀ s, s < 1 → k₁ s = k₂ s) ∧ recLaw 1 k₁ ≠ recLaw 1 k₂ := by
  sorry

/-- **An exposure granted above `E` is seen (control for `Veil.LimitsII.hazard_beyond_granted`).** A hazard `x/1000`
and one that agrees with it up to `1` and is `1` above, at an exposure of `2` granted in the one round, give the record
different laws. -/
theorem hazard_needs_exposure_within :
    ¬ ∀ (E : ℝ) (e : (s : ℕ) → (Fin s → Bool) → ℝ) (h₁ h₂ : ℝ → ℝ), (∀ x, 0 ≤ x → x ≤ E → h₁ x = h₂ x) →
      recLaw 1 (fun s past => h₁ (e s past)) = recLaw 1 (fun s past => h₂ (e s past)) := by
  sorry

/-! ## The size of the adversary (Section 11, "The size of the adversary") -/

/-- **The count is not a bound once a share returns (control for `Veil.LimitsII.forfeit_share_fronts`).** With half
the forfeit returned, capital equal to one deposit fields two fronts, above the count `⌊β/b⌋ = 1`. -/
theorem count_not_bound_with_return :
    ¬ ∀ F : ℕ, (F : ℝ) * ((1 - 1 / 2) * 1) ≤ 1 → F ≤ ⌊(1 : ℝ) / 1⌋₊ := by
  sorry

/-! ## Harm that builds slowly (Section 11, "Harm that builds slowly") -/

/-- **No recovery, no finite kernel (control for `Veil.LimitsII.upper_unrolled`).** With `ρ = 0` the kernel
`(1 − ρ)^j` does not sum. -/
theorem kernel_needs_recovery : ¬ Summable (fun j : ℕ => ((1 : ℝ) - 0) ^ j) := by
  sorry

/-- **A barrier rate above `1` does not keep the safe set (control for `Veil.LimitsII.barrier_discrete`).** With
`γ = 3`, `B_t = (−2)^t` meets `B_{t+1} − B_t + γ B_t ≥ 0` from `B_0 = 1` and is negative in round `1`. -/
theorem barrier_needs_gamma_le_one :
    ∃ B : ℕ → ℝ, (∀ t, 0 ≤ B (t + 1) - B t + 3 * B t) ∧ 0 ≤ B 0 ∧ ¬ (0 ≤ B 1) := by
  sorry

/-- **The detector's guarantee does not absorb the rise bound's failure (control for
`Veil.LimitsII.alarm_chance_certified_rise`).** With the rise bound failing on every outcome (`G` everything) and an
alarm that is never late, the stock passes `x* = 1` with certainty: the chance is not at most `δa = 0`, and the bound's
failure must be added. -/
theorem certified_rise_failure_counts :
    ¬ ∀ (μ : Measure Unit) [IsProbabilityMeasure μ] (X : Unit → ℕ → ℝ) (A : Unit → ℕ∞),
      μ {ω | ∃ τ : ℕ, (1 : ℝ) - 0 * ((0 : ℕ) + 1) - 0 < X ω τ ∧
        (∀ s, s < τ → X ω s ≤ (1 : ℝ) - 0 * ((0 : ℕ) + 1) - 0) ∧ ((τ + 0 : ℕ) : ℕ∞) < A ω} ≤ 0 →
      μ {ω | ∃ t, (1 : ℝ) < X ω t} ≤ 0 := by
  sorry

/-- **A floor above the true rate does not bound the share (control for `Veil.LimitsII.dose_split`).** With no
recovery (`r = 0`) and a stated floor of `1/2`, a contribution of `1` in the first round has decayed share `1` after
two rounds, above the `1/2` the floor gives it. -/
theorem dose_floor_needs_floor :
    ¬ (∀ u : ℕ, (1 / 2 : ℝ) ≤ (fun _ => (0 : ℝ)) u) ∧
      ¬ (doseShare (fun _ => 0) (fun u => if u = 0 then 1 else 0) 2 ≤
        doseShare (fun _ => 1 / 2) (fun u => if u = 0 then 1 else 0) 2) := by
  sorry

/-! ## Algorithmic efficiency and the outside (Section 11, Propositions 11.12 and 11.13) -/

/-- **Capability that is not homogeneous moves the share (control for `Veil.LimitsII.homogeneous_share`).** With
capability `x/(1 + x)`, compute `1` against `3` and a common efficiency of `2`, the share moves from `2/5` to
`7/16`. -/
theorem share_needs_homogeneous :
    ¬ ∀ (f : ℝ → ℝ) (E a b : ℝ), 0 < E → capShare f (E * a) (E * b) = capShare f a b := by
  sorry

/-- **The chance of no harm needs the daily floor (control for `Veil.LimitsII.no_harm_numbers`).** Days whose chance
of no harm may be `1` leave the chance of no harm over a year at `1`, above `0.9642`. -/
theorem survival_needs_daily_floor :
    ¬ ∀ q : ℕ → ℝ, (∀ t, 0 ≤ q t ∧ q t ≤ 1) → ∏ t ∈ Finset.range 365, q t ≤ 9642 / 10000 := by
  sorry

/-! ## Harm that happens once (Section 11, "Harm that happens once") -/

/-- **A procedure that may certify after the harm (control for `Veil.LimitsII.once_from_procedure`).** A procedure
that certifies at unit `1` whatever the record shows, harm or not, depends only on the first unit, but at a chance of
harm `1/2` it certifies with chance `1`, not `(1 − 1/2)^1` times its chance on the clean record. -/
theorem once_needs_stop :
    let κ : ℕ → (Fin 1 → Bool) → ℝ := fun _ _ => 1
    (∀ n (h h' : Fin 1 → Bool), (∀ i : Fin 1, (i : ℕ) < n → h i = h' i) → κ n h = κ n h') ∧
      ∑ h, Veil.EntryII.recordLaw 1 (1 / 2) h * κ 1 h ≠ (1 - 1 / 2) ^ 1 * κ 1 (fun _ => false) := by
  sorry

/-! ## Participation (Section 11, "What the guarantee leaves open") -/

/-- **At a cost of `1`, both committing is no strict equilibrium (control for `Veil.LimitsII.participation_cost`).**
With `c = 1`, a provider whose partner commits gains nothing by committing. -/
theorem commitment_cost_below_one : ¬ (commitPayoffC 1 false true < commitPayoffC 1 true true) := by
  sorry

end

end Veil.LimitsIIControls
