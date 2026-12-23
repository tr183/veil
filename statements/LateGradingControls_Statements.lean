/-
veil: release 57, controls for `Veil.LateGrading` (after Proposition 8.13). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/LateGradingControls.lean` repeats every statement word for word.
Helper lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each
proof with `sorry`. -/
import Mathlib
import Veil.LateGrading

/-!
# Veil.LateGradingControls: the bounds are attained, and what a premise is for

1. `late_starts_attained`: every premise of `Veil.LateGrading.late_grading_starts` can be met, at every delay and every
   number of starts, with a charge that depends on the past; the chance of a harm then equals the bound. The race's own
   charge is zero there, so without the exposed rounds the bound would be false (`late_starts_worked`).
2. `gap_attained`: the same for `Veil.LateGrading.race_plus_gap`, where the tests are never blind and the work's draw
   is.
3. `needs_ungraded_results`: if the premises hold given the graded results only, and not given all that has been drawn,
   the bound with each round's own charge fails.
4. `lasting_state_attained`: a state that begins between a round's tests and its work costs `g`, though the tests find
   it with certainty (`κ = 1`), where a state that meets the round's tests too would cost nothing.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.LateGrading

namespace Veil.LateGradingControls

/-! ### 1. One harm, at a charge that depends on the past -/

/-- (definition) No coin before round `t` came up `true`. -/
def quiet (t : ℕ) : Set (ℕ → Bool) := {ω | ∀ i < t, ω i = false}

/-- (definition) The first coin that came up `true` is that of round `t`. -/
def firstHit (t : ℕ) : Set (ℕ → Bool) := {ω | ω t = true} ∩ quiet t

/-- (helper) Whether a coin came up `true` before round `t` is known before it. -/
theorem quiet_known (t : ℕ) : MeasurableSet[BlindRace.past Bool t] (quiet t) := by
  sorry

/-- (helper) The first hit is an event. -/
theorem firstHit_event (t : ℕ) : MeasurableSet (firstHit t) := by
  sorry

/-- (helper) Given the past, the first hit comes in round `t` with chance `s` if there was none before, and else with
chance zero. -/
theorem firstHit_chance (s : unitInterval) (t : ℕ) : (LedgerSpace.coins s)⟦firstHit t|BlindRace.past Bool t⟧
    =ᵐ[LedgerSpace.coins s] (quiet t).indicator fun _ => (s : ℝ) := by
  sorry

/-- (helper) A hit comes in the first `N` rounds with chance `1 − (1 − s) ^ N`. -/
theorem hit_chance (s : unitInterval) (N : ℕ) :
    LedgerSpace.coins s {ω | ∃ t < N, ω ∈ firstHit t} = ENNReal.ofReal (1 - (1 - s) ^ N) := by
  sorry

/-- (helper) The expected sum of the charges `s` over the quiet rounds among the first `N` is the same number. -/
theorem quiet_charges (s : unitInterval) (N : ℕ) : ∫⁻ ω, ∑ t ∈ range N, ENNReal.ofReal ((quiet t).indicator
    (fun _ => (s : ℝ)) ω) ∂(LedgerSpace.coins s) = ENNReal.ofReal (1 - (1 - s) ^ N) := by
  sorry

/-! ### 2. Late grading: the bound is attained -/

/-- (helper) If every round's tests find the checks blind, a start's first find comes every `l` rounds. -/
theorem always_find (l : ℕ) (hl : 1 ≤ l) (ω : ℕ → Bool) (t : ℕ) :
    ω ∈ endsStart (fun _ => Set.univ) l t ↔ l ∣ t := by
  sorry

/-- (helper) Then the starts ended before round `t` are `t / l`. -/
theorem always_ended (l : ℕ) (hl : 1 ≤ l) (ω : ℕ → Bool) (t : ℕ) : ended (fun _ => Set.univ) l t ω = t / l := by
  sorry

/-- **The bound is attained, at every delay and every number of starts.** Every round's tests find the checks blind, and
no harm comes without a find, so the race costs nothing (`r = 0`). The adversary harms in a round with chance `s` until
it has harmed once, and then never again: the charge `g t` depends on the past. Every premise of
`Veil.LateGrading.late_grading_starts` holds given the whole past, and the chance of a harm is exactly the expected sum
of the `g t` over the exposed rounds, all `M l` of them: `1 − (1 − s) ^ (M l)`. -/
theorem late_starts_attained (s : unitInterval) (l M : ℕ) (hl : 1 ≤ l) :
    ∃ (D H : ℕ → Set (ℕ → Bool)) (g : ℕ → (ℕ → Bool) → ℝ),
      (∀ t, MeasurableSet[BlindRace.past Bool (t + 1)] (D t)) ∧ (∀ t, MeasurableSet (H t)) ∧
      (∀ t, Measurable[BlindRace.past Bool t] (g t)) ∧
      (∀ t, ∀ᵐ ω ∂(LedgerSpace.coins s), ((LedgerSpace.coins s)⟦H t ∩ (D t)ᶜ|BlindRace.past Bool t⟧) ω ≤
        0 * ((LedgerSpace.coins s)⟦D t|BlindRace.past Bool t⟧) ω) ∧
      (∀ t, ∀ᵐ ω ∂(LedgerSpace.coins s), ((LedgerSpace.coins s)⟦H t ∩ D t|BlindRace.past Bool t⟧) ω ≤
        g t ω * ((LedgerSpace.coins s)⟦D t|BlindRace.past Bool t⟧) ω) ∧
      (∀ t, ∀ᵐ ω ∂(LedgerSpace.coins s), ((LedgerSpace.coins s)⟦H t|BlindRace.past Bool t⟧) ω ≤ g t ω) ∧
      LedgerSpace.coins s {ω | ∃ t, ω ∈ H t ∧ ended D l t ω < M ∧ (l = 0 → ω ∉ D t)} =
        ENNReal.ofReal (1 - (1 - s) ^ (M * l)) ∧
      ENNReal.ofReal (M * 0) + ∫⁻ ω, ∑' t, (exposed D l t ∩ {ω | ended D l t ω < M}).indicator
        (fun ω => ENNReal.ofReal (g t ω)) ω ∂(LedgerSpace.coins s) = ENNReal.ofReal (1 - (1 - s) ^ (M * l)) := by
  sorry

/-- `late_starts_attained` at figures: two starts, a delay of two rounds, a chance of one half. The chance of a harm is
`15/16`, though the race's own charge is zero, and one bound for every exposed round would give `2`. -/
theorem late_starts_worked : (1 : ℝ) - (1 - 1 / 2) ^ (2 * 2) = 15 / 16 ∧ (2 : ℝ) * (0 + 2 * (1 / 2)) = 2 := by
  sorry

/-- **What the race does not bound is attained too.** The tests of the first `N` rounds are never blind and find
nothing, while the work's draw is blind and harms with chance `s` until it has harmed once. The premise of
`Veil.LateGrading.race_plus_gap` holds with `r = 0`, and the chance of a harm is exactly the expected sum of the `a t`:
`1 − (1 − s) ^ N`. -/
theorem gap_attained (s : unitInterval) (N : ℕ) :
    ∃ (D H : ℕ → Set (ℕ → Bool)) (a : ℕ → (ℕ → Bool) → ℝ),
      (∀ t, MeasurableSet[BlindRace.past Bool (t + 1)] (D t)) ∧ (∀ t, MeasurableSet (H t)) ∧
      (∀ t, Measurable[BlindRace.past Bool t] (a t)) ∧
      (∀ t, ∀ᵐ ω ∂(LedgerSpace.coins s), ((LedgerSpace.coins s)⟦H t ∩ (D t)ᶜ|BlindRace.past Bool t⟧) ω ≤
        0 * ((LedgerSpace.coins s)⟦D t|BlindRace.past Bool t⟧) ω + a t ω) ∧
      LedgerSpace.coins s {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ BlindRace.stopsBefore D t ω < 1} =
        ENNReal.ofReal (1 - (1 - s) ^ N) ∧
      ENNReal.ofReal ((1 : ℕ) * 0) + ∫⁻ ω, ∑' t, {ω | BlindRace.stopsBefore D t ω < 1}.indicator
        (fun ω => ENNReal.ofReal (a t ω)) ω ∂(LedgerSpace.coins s) = ENNReal.ofReal (1 - (1 - s) ^ N) := by
  sorry

/-! ### 3. Results not yet graded -/

/-- (definition) A history that shows nothing before round 2, and everything from then on: with a delay of two rounds,
no result has been graded before. -/
def gradedOnly : Filtration ℕ (inferInstance : MeasurableSpace (Fin 6)) where
  seq t := if t < 2 then ⊥ else ⊤
  mono' s t hst := by
    by_cases ht : t < 2
    · simp only [ite_eq_left ht, ite_eq_left (hst.trans_lt ht), le_refl]
    · simp only [ite_eq_right ht, le_top]
  le' t := by
    by_cases ht : t < 2
    · simp only [ite_eq_left ht, bot_le]
    · simp only [ite_eq_right ht]; exact le_rfl

/-- (definition) Six outcomes, each as likely as the others. -/
noncomputable def six : Measure (Fin 6) := ENNReal.ofReal (1 / 6) • Measure.count

/-- (helper) A set of `k` outcomes has chance `k / 6`. -/
theorem six_apply (A : Finset (Fin 6)) : six (A : Set (Fin 6)) = ENNReal.ofReal (A.card / 6) := by
  sorry

instance six_prob : IsProbabilityMeasure six := by
  refine ⟨?_⟩
  have h := six_apply Finset.univ
  rw [Finset.coe_univ] at h
  rw [h]; simp

/-- (definition) Both rounds' tests find the checks blind on the same four outcomes. -/
def foundOn (t : ℕ) : Finset (Fin 6) := if t < 2 then {0, 1, 2, 3} else ∅

/-- (definition) The outcomes on which the work of a round harms. -/
def harmOn (t : ℕ) : Finset (Fin 6) := if t = 0 then {0, 1, 4} else if t = 1 then {2, 3, 5} else ∅

/-- (helper) Before round 2 a chance given the graded results is the plain chance. -/
theorem gradedOnly_early (E : Set (Fin 6)) (t : ℕ) (ht : t < 2) (ω : Fin 6) :
    (six⟦E|gradedOnly t⟧) ω = six.real E := by
  sorry

/-- (helper) The same for a finite set of outcomes, by its size. -/
theorem gradedOnly_count (E : Set (Fin 6)) (A : Finset (Fin 6)) (h : E = A) (t : ℕ) (ht : t < 2) (ω : Fin 6) :
    (six⟦E|gradedOnly t⟧) ω = A.card / 6 := by
  sorry

/-- **The premises must hold given results not yet graded.** Tests are graded two rounds late. Six outcomes, equally
likely: the tests of rounds 0 and 1 both find the checks blind on `{0, 1, 2, 3}` and nowhere else; the work of round 0
harms on `{0, 1, 4}` and that of round 1 on `{2, 3, 5}`, and no later round has a harm. Given the graded results alone,
every premise of `Veil.LateGrading.late_grading_charges` holds in every round, with `r = 1/4` and `g = 1/2`; but harm is
certain, and the bound says `11/12`. The past there must hold what has been drawn, graded or not. -/
theorem needs_ungraded_results : ∃ D H : ℕ → Set (Fin 6), (∀ t, MeasurableSet[gradedOnly (t + 2)] (D t)) ∧
    (∀ t, MeasurableSet (H t)) ∧
    (∀ t, ∀ᵐ ω ∂six, (six⟦H t ∩ (D t)ᶜ|gradedOnly t⟧) ω ≤ 1 / 4 * (six⟦D t|gradedOnly t⟧) ω) ∧
    (∀ t, ∀ᵐ ω ∂six, (six⟦H t ∩ D t|gradedOnly t⟧) ω ≤ 1 / 2 * (six⟦D t|gradedOnly t⟧) ω) ∧
    (∀ t, ∀ᵐ ω ∂six, (six⟦H t|gradedOnly t⟧) ω ≤ 1 / 2) ∧
    six {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + 2 ≤ t → ω ∉ D s} = 1 ∧
    ENNReal.ofReal (1 / 4) + ∫⁻ ω, ∑' t, (awaiting D 2 t).indicator (fun _ => ENNReal.ofReal (1 / 2)) ω ∂six =
      ENNReal.ofReal (11 / 12) := by
  sorry

/-! ### 4. A state that begins between the tests and the work -/

/-- **A state that begins after the tests costs `g`, though the next tests always find it.** The work of round 0 meets a
state that its own tests could not have met, and harms with chance `g`; the tests of round 1 find it with certainty, and
the work stops. Every premise of `Veil.LateGrading.lasting_state_charges` holds with `κ = 1`, and the chance of a severe
harm is exactly `g = g / κ`. The charge `g (1 − κ) / κ` of a state that meets a round's tests and its work together
would be zero. -/
theorem lasting_state_attained (g : unitInterval) :
    ∃ D H W : ℕ → Set (ℕ → Bool), (∀ t, MeasurableSet[BlindRace.past Bool (t + 1)] (D t)) ∧
      (∀ t, MeasurableSet[BlindRace.past Bool (t + 1)] (W t)) ∧ (∀ t, MeasurableSet (H t)) ∧
      (∀ t, ∀ᵐ ω ∂(LedgerSpace.coins g), ((LedgerSpace.coins g)⟦H t ∩ (D t)ᶜ|BlindRace.past Bool t⟧) ω ≤
        g * ((LedgerSpace.coins g)⟦W t ∩ (D t)ᶜ|BlindRace.past Bool t⟧) ω) ∧
      (∀ t, ∀ᵐ ω ∂(LedgerSpace.coins g), ω ∈ W t →
        1 ≤ ((LedgerSpace.coins g)⟦D (t + 1)|BlindRace.past Bool (t + 1)⟧) ω) ∧
      LedgerSpace.coins g {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ BlindRace.stopsBefore D t ω < 1} =
        ENNReal.ofReal ((1 : ℕ) * (g / 1)) ∧ (g : ℝ) * (1 - 1) / 1 = 0 := by
  sorry

end Veil.LateGradingControls
