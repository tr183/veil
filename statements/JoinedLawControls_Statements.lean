/-
veil: release 55, negative controls for `Veil.JoinedLaw` (Section 11). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/JoinedLawControls.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.JoinedLaw

/-!
# Veil.JoinedLawControls: negative controls for `Veil.JoinedLaw`

Each control drops a premise of Proposition 11.24 and keeps the others: a chance of another failure that is given every
past; a level that starts at `x₀`; failures close enough to one another; and a world in which failures last forever.
That "never rise" is needed, and that a kind must belong to a whole episode, are shown in `Veil.JoinedLaw` itself
(`never_rise_needed`, `kinds_apart_fail`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open Veil.JoinedLaw

namespace Veil.JoinedLawControls

/-- (definition) One fair coin. -/
noncomputable def fair : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count

/-- (helper) The chance that the coin shows `b`. -/
theorem fair_eq (b : Bool) : fair {ω | ω = b} = 1 / 2 := by
  sorry

/-- **The chance of another failure must be given every past.** One fair coin decides for all rounds. In every round the
gate is down with chance `1/2`, whatever is known only of the round's number; but `N` failures in a row have chance
`1/2` for every `N`, and not `(1/2) ^ N`. Given the first failure the chance of another is `1`. -/
theorem bound_needs_every_past (N : ℕ) (hN : 2 ≤ N) :
    (∀ _t : ℕ, fair {ω | ω = true} = 1 / 2) ∧ fair (⋂ _t ∈ range N, {ω | ω = true}) = 1 / 2 ∧
      (1 / 2 : ℝ≥0∞) * (1 / 2) ^ (N - 1) < 1 / 2 := by
  sorry

/-- **`run_brings_harm` needs a level of at least `x₀` at the start of the run.** Nothing recovers, a failed round adds
`1`, and `x₀ = 1/2` lies half a unit below the threshold `1`: one failure is what the harm needs. From an empty stock
one failed round brings the level to `1` only. -/
theorem run_needs_its_start :
    Needs 0 (1 / 2) 1 1 1 ∧ ∃ X : ℕ → ℝ, X 0 = 0 ∧ (∀ i < 1, (1 - 0) * X (0 + i) + 1 ≤ X (0 + i + 1)) ∧
      ¬ 1 < X (0 + 1) := by
  sorry

/-- **Failures without end do no harm if they stay apart.** With the stock of `example_stock` two failures bring the
harm, and one round clears the first. If the gate is down in every even round, it fails in infinitely many rounds; yet
the level never passes the threshold `10`. So the sum in Proposition 11.24(b) must be of runs, not of failures. -/
theorem failures_apart_do_no_harm (X : ℕ → ℝ) (hX : Stock (2 / 3) 3 8 {t | Even t} X) (t : ℕ) : X t ≤ 10 := by
  sorry

/-- **`no_bound_from_record` needs a world in which failures last forever.** With one world, in which another failure
comes with chance `1/2`, the constant bound `1/2` is right for certain; it is below `1` for certain too. A premise that
rules out the worst world is what gives a bound; the record alone does not. -/
theorem record_needs_a_bad_world :
    (Measure.dirac ()) {_y : Unit | (1 / 2 : ℝ) < 1 / 2} = 0 ∧
      (Measure.dirac ()) {_y : Unit | (1 / 2 : ℝ) < 1} = 1 := by
  sorry

end Veil.JoinedLawControls
