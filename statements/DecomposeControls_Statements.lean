/-
veil: release 52, negative controls for `Veil.Decompose` (Propositions 5.8, 5.9, and 10.25, and Lemma S6.1). STATEMENTS,
9 December 2026. Every proof here is `sorry`. The proof file `Veil/DecomposeControls.lean` repeats every statement word for word. Helper lemmas
carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. Each control drops one premise of a result in `Veil.Decompose` and shows that its conclusion fails, or
checks the arithmetic of a counterexample the paper gives.
-/
import Mathlib
import Veil.Decompose

open Set MeasureTheory
open scoped Pointwise ENNReal

set_option linter.unusedSectionVars false

namespace Veil.DecomposeControls

open Veil.Decompose

/-! ## Lemma S6.1 needs monotony and a feasible set closed downward -/

/-- **Without monotony, a frontier can discard the best point.** With `P = {0, 1}`, `Q = {0}`, and the map
`a ↦ −a`, which is antitone, `−1` is on the frontier of the images, but it is not an image of the frontiers. -/
theorem nonmonotone_breaks_front :
    (-1 : ℤ) ∈ front (image2 (fun (a _ : ℤ) => -a) ({0, 1} : Set ℤ) ({0} : Set ℤ)) ∧
      (-1 : ℤ) ∉ image2 (fun (a _ : ℤ) => -a) (front ({0, 1} : Set ℤ)) (front ({0} : Set ℤ)) := by
  sorry

/-- **With a feasible set not closed downward, a frontier can discard the only feasible point.** With
`P = {0, 1}`, the identity, and the feasible set `{z ≥ 1}`, `1` is the frontier of the feasible images, but no
image of the frontier is feasible. -/
theorem upper_set_breaks_front :
    (1 : ℤ) ∈ front (image2 (fun (a _ : ℤ) => a) ({0, 1} : Set ℤ) ({0} : Set ℤ) ∩ {z | 1 ≤ z}) ∧
      (1 : ℤ) ∉ image2 (fun (a _ : ℤ) => a) (front ({0, 1} : Set ℤ)) (front ({0} : Set ℤ)) := by
  sorry

/-! ## Proposition 5.8 needs each of its premises

One round, one sample point, the harm certain; `δ = L₀ = 0`. Each control meets every premise but one, and the
chance of harm, `1`, exceeds `δ + L₀ = 0`. -/

/-- The measure: all weight on the one point. -/
noncomputable abbrev μ₁ : Measure Unit := Measure.dirac ()

/-- (helper) Harm in the one round covers the one point. -/
theorem harm_all : (⋃ t ∈ Finset.range 1, (univ : Set Unit)) = univ := by
  sorry

/-- (helper) The conclusion of `ledgers_compose` fails. -/
theorem harm_exceeds : ¬ μ₁ (⋃ t ∈ Finset.range 1, (fun _ : ℕ => (univ : Set Unit)) (t + 1)) ≤ 0 + 0 := by
  sorry

/-- (helper) The one ledger's events cover the harm. -/
theorem attr_one : Attribution ({0} : Finset ℕ) 1 (fun _ => (univ : Set Unit)) (fun _ _ => univ) := by
  sorry

/-- **Attribution is needed**: no ledger charges the harm. -/
theorem attribution_needed :
    ¬ Attribution (∅ : Finset ℕ) 1 (fun _ => (univ : Set Unit)) (fun _ _ => ∅) ∧
      Falls (∅ : Finset ℕ) 1 (fun _ _ => (univ : Set Unit)) ∧
      Cover μ₁ (∅ : Finset ℕ) 1 (fun _ _ => ∅) (fun _ _ => univ) (fun _ _ _ => 0) ∧
      Meas (∅ : Finset ℕ) 1 (fun _ _ (_ : Unit) => (0 : ℝ≥0∞)) ∧
      Spend (∅ : Finset ℕ) 1 (fun _ _ (_ : Unit) => (0 : ℝ≥0∞)) 0 ∧
      Certs μ₁ (∅ : Finset ℕ) 1 (fun _ _ => (univ : Set Unit)) 0 ∧
      ¬ μ₁ (⋃ t ∈ Finset.range 1, (fun _ : ℕ => (univ : Set Unit)) (t + 1)) ≤ 0 + 0 := by
  sorry

/-- **Certificates must stay fallen**: a certificate that failed in round 0 and holds again by the horizon. -/
theorem falls_needed :
    Attribution ({0} : Finset ℕ) 1 (fun _ => (univ : Set Unit)) (fun _ _ => univ) ∧
      ¬ Falls ({0} : Finset ℕ) 1 (fun _ t => if t = 0 then (∅ : Set Unit) else univ) ∧
      Cover μ₁ ({0} : Finset ℕ) 1 (fun _ _ => univ) (fun _ t => if t = 0 then ∅ else univ)
        (fun _ _ _ => 0) ∧
      Meas ({0} : Finset ℕ) 1 (fun _ _ (_ : Unit) => (0 : ℝ≥0∞)) ∧
      Spend ({0} : Finset ℕ) 1 (fun _ _ (_ : Unit) => (0 : ℝ≥0∞)) 0 ∧
      Certs μ₁ ({0} : Finset ℕ) 1 (fun _ t => if t = 0 then (∅ : Set Unit) else univ) 0 ∧
      ¬ μ₁ (⋃ t ∈ Finset.range 1, (fun _ : ℕ => (univ : Set Unit)) (t + 1)) ≤ 0 + 0 := by
  sorry

/-- **Each ledger's cover is needed**: the ledger charges nothing for a certain harm. -/
theorem cover_needed :
    Attribution ({0} : Finset ℕ) 1 (fun _ => (univ : Set Unit)) (fun _ _ => univ) ∧
      Falls ({0} : Finset ℕ) 1 (fun _ _ => (univ : Set Unit)) ∧
      ¬ Cover μ₁ ({0} : Finset ℕ) 1 (fun _ _ => univ) (fun _ _ => univ) (fun _ _ _ => 0) ∧
      Meas ({0} : Finset ℕ) 1 (fun _ _ (_ : Unit) => (0 : ℝ≥0∞)) ∧
      Spend ({0} : Finset ℕ) 1 (fun _ _ (_ : Unit) => (0 : ℝ≥0∞)) 0 ∧
      Certs μ₁ ({0} : Finset ℕ) 1 (fun _ _ => (univ : Set Unit)) 0 ∧
      ¬ μ₁ (⋃ t ∈ Finset.range 1, (fun _ : ℕ => (univ : Set Unit)) (t + 1)) ≤ 0 + 0 := by
  sorry

/-- **The joint spend is needed**: the ledger is allotted `1` against an allowance of `0`. -/
theorem spend_needed :
    Attribution ({0} : Finset ℕ) 1 (fun _ => (univ : Set Unit)) (fun _ _ => univ) ∧
      Falls ({0} : Finset ℕ) 1 (fun _ _ => (univ : Set Unit)) ∧
      Cover μ₁ ({0} : Finset ℕ) 1 (fun _ _ => univ) (fun _ _ => univ) (fun _ _ _ => 1) ∧
      Meas ({0} : Finset ℕ) 1 (fun _ _ (_ : Unit) => (1 : ℝ≥0∞)) ∧
      ¬ Spend ({0} : Finset ℕ) 1 (fun _ _ (_ : Unit) => (1 : ℝ≥0∞)) 0 ∧
      Certs μ₁ ({0} : Finset ℕ) 1 (fun _ _ => (univ : Set Unit)) 0 ∧
      ¬ μ₁ (⋃ t ∈ Finset.range 1, (fun _ : ℕ => (univ : Set Unit)) (t + 1)) ≤ 0 + 0 := by
  sorry

/-- **The certificates are needed**: the ledger's certificate fails with certainty, counted in no `δ`. -/
theorem certs_needed :
    Attribution ({0} : Finset ℕ) 1 (fun _ => (univ : Set Unit)) (fun _ _ => univ) ∧
      Falls ({0} : Finset ℕ) 1 (fun _ _ => (∅ : Set Unit)) ∧
      Cover μ₁ ({0} : Finset ℕ) 1 (fun _ _ => univ) (fun _ _ => ∅) (fun _ _ _ => 0) ∧
      Meas ({0} : Finset ℕ) 1 (fun _ _ (_ : Unit) => (0 : ℝ≥0∞)) ∧
      Spend ({0} : Finset ℕ) 1 (fun _ _ (_ : Unit) => (0 : ℝ≥0∞)) 0 ∧
      ¬ Certs μ₁ ({0} : Finset ℕ) 1 (fun _ _ => (∅ : Set Unit)) 0 ∧
      ¬ μ₁ (⋃ t ∈ Finset.range 1, (fun _ : ℕ => (univ : Set Unit)) (t + 1)) ≤ 0 + 0 := by
  sorry

/-! ## Proposition 5.8, an adversary that concentrates: a split of the adversary's seats fixed in advance undercharges -/

/-- Exposures: four seats at `10` in the first subsystem, four at `1` in the second. -/
def ex (i : Fin 8) : ℝ := if i.val < 4 then 10 else 1

/-- The first subsystem's seats. -/
def sA : Finset (Fin 8) := Finset.univ.filter fun i => i.val < 4

/-- The second subsystem's seats. -/
def sB : Finset (Fin 8) := Finset.univ.filter fun i => ¬ i.val < 4

/-- **A split `2 + 2` fixed in advance undercharges.** Each subsystem charges any `2` of its own seats (`20` and
`2`), but the adversary puts all `4` parties in the first subsystem and harms at `40 > 22`. -/
theorem fixed_seat_split_undercharges :
    (∀ u ⊆ sA, u.card ≤ 2 → ∑ i ∈ u, ex i ≤ 20) ∧ (∀ u ⊆ sB, u.card ≤ 2 → ∑ i ∈ u, ex i ≤ 2) ∧
      sA.card ≤ 4 ∧ ∑ i ∈ sA, ex i = 40 ∧ (20 : ℝ) + 2 < 40 := by
  sorry

/-- **Charging the whole adversary in each subsystem is valid here**: the first subsystem's `Top_4` is `40`,
the second's `4`, and `seats_split` covers every placement of `4` seats with `44`. -/
theorem whole_adversary_covers (t : Finset (Fin 8)) (ht : t ⊆ sA ∪ sB) (hm : t.card ≤ 4) :
    ∑ i ∈ t, ex i ≤ 40 + 4 := by
  sorry

/-! ## Proposition 5.8, harm that aggregates: a stock that aggregates -/

/-- **Each below the threshold, together over it.** Two stocks at `0.6` of the threshold `1`: neither subsystem's
own harm event occurs, and the sum crosses. -/
theorem aggregate_stock : (0.6 : ℝ) < 1 ∧ (0.6 : ℝ) < 1 ∧ (1 : ℝ) ≤ 0.6 + 0.6 := by
  sorry

/-! ## Proposition 5.9(b): unequal marginal values can be improved -/

/-- **An equal split is improvable when the weights differ.** With values `2 log L₁` and `log L₂` and `L₀ = 2`, the
equal split `(1, 1)` gives `0`, and the split proportional to the weights, `(4/3, 2/3)`, gives `log (32/27) > 0`. -/
theorem unequal_marginals_improvable :
    (1 : ℝ) + 1 = 2 ∧ (4 / 3 : ℝ) + 2 / 3 = 2 ∧
      2 * Real.log 1 + 1 * Real.log 1 < 2 * Real.log (4 / 3) + 1 * Real.log (2 / 3) := by
  sorry

/-! ## Proposition 5.9(e): allowance moved on information outside the receiver's certificate

Two rounds; in each the hidden state is bad with chance `1/2`, independently, and a fair coin decides harm. The
receiver's certified rate, averaged over what it cannot see, is `p = 1/2`; the giver sees the state. -/

/-- A path: the state in round 1, the state in round 2 (bad is `true`), and the coin. Each path has weight `1/8`. -/
abbrev Path := Bool × Bool × Bool

/-- Moved on the giver's information: at the first bad round the receiver is handed `1/4` and exposes `1/2`,
which harms in the bad state when the coin says so. -/
def harmPriv (ω : Path) : Bool := (ω.1 || ω.2.1) && ω.2.2

/-- The receiver's allotment on each path: `1/4` when the transfer comes, otherwise nothing. -/
def allotPriv (ω : Path) : ℚ := if (ω.1 || ω.2.1) = true then 1 / 4 else 0

/-- Moved on a schedule fixed in advance: the transfer comes in round 1 whatever the state. -/
def harmSched (ω : Path) : Bool := ω.1 && ω.2.2

/-- **Moved on the giver's information.** Every path's allotment is within `1/4`, the receiver's expected
allotment is `3/16`, and the chance of harm is `3/8 > 1/4`: the receiver's cover fails. -/
theorem reallocation_on_private_information :
    (∀ ω, allotPriv ω ≤ 1 / 4) ∧
      (∑ ω : Path, if harmPriv ω = true then (1 / 8 : ℚ) else 0) = 3 / 8 ∧
      (∑ ω : Path, (1 / 8 : ℚ) * allotPriv ω) = 3 / 16 ∧ (1 / 4 : ℚ) < 3 / 8 := by
  sorry

/-- **Moved on a schedule fixed in advance.** The chance of harm is `1/4`, as charged. -/
theorem reallocation_on_schedule :
    (∑ ω : Path, if harmSched ω = true then (1 / 8 : ℚ) else 0) = 1 / 4 := by
  sorry

/-! ## Proposition 10.25: a class counted by its worst route is one route -/

/-- **A class counted by its worst route is one route (Proposition 10.25).** One subsystem's two options give its
routes in two classes `(1, 0)` and `(0, 1)`, the same internal bound `1` when each part counts its own routes; with the
other subsystem's routes at `(1, 0)`, the whole has bound `1` with the first option and `2` with the second. -/
theorem class_is_one_route :
    ((1 : ℚ) + 0 = 0 + 1) ∧ max (1 : ℚ) 1 + max (0 : ℚ) 0 = 1 ∧ max (0 : ℚ) 1 + max (1 : ℚ) 0 = 2 := by
  sorry

end Veil.DecomposeControls
