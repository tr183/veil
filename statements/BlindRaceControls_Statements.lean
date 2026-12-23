/-
veil: release 56, negative controls for `Veil.BlindRace` (Proposition 8.13). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/BlindRaceControls.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.BlindRace

/-!
# Veil.BlindRaceControls: what each premise of the race is for

Each control keeps the other premises of `Veil.BlindRace.blind_race` and drops one. Most use independent rounds of one
law (`Veil.BlindRace.rounds`): `d` is the chance that a round's tests find the checks blind, `h` the chance that its
live work harms through a blind draw.

1. The stop: without it, or with restarts that nothing limits, harm is certain at every `x` above zero
   (`needs_the_stop`), also where the live work runs before the tests (`needs_the_stop_every_round`). New starts need
   new plants: with one restart on plants that the first find has given away, harm is certain (`reused_plants`).
2. Tests that stand for the work: if the test draws are blind less often than the live one, the bound `g / B` fails at
   every `B` (`needs_transfer`); tests that never find the blind spot leave harm certain (`tests_never_blind`). `κ` is
   the least over the kinds of blind spot: with the average the bound fails (`mean_over_kinds_fails`).
3. Draws of their own: test draws that share one cause count as one, however many there are
   (`shared_cause_counts_once`, `shared_cause_breaks_bound`); so do test draws that share one batch of plants
   (`shared_batch_breaks_bound`); the bound of a sealed lot is attained (`sealed_lot_attained`), and a lot that is known
   before the draws are fixed bounds nothing (`known_lot_bounds_nothing`).
4. Tests graded before the work: graded after it, the chance can be `g` itself at every `B` (`late_grading_attained`).
5. The premise on harm is about rounds in which no test found a blind draw (`harm_given_clear_needed`), and the past
   must hold the results of earlier tests (`needs_the_past`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.BlindRace

namespace Veil.BlindRaceControls

/-! ### 1. The stop -/

/-- (helper) What has a chance above zero in every round comes, sooner or later. -/
theorem ever_certain (d h : unitInterval) (E : Set (Bool × Bool)) (hE : 0 < ((coin d).prod (coin h)).real E) :
    rounds d h {ω | ∃ t, ω t ∈ E} = 1 := by
  sorry

/-- **Without the stop, harm is certain.** Work that goes on after a blind draw, or starts again after each without
limit: the premises on the draws and on the harm hold with equality, at any fixed `x` strictly between zero and one and
at every number `B` of test draws, and the chance of a harm through a blind round, ever, is one. -/
theorem needs_the_stop (B : ℕ) (g x : unitInterval) (hg : 0 < (g : ℝ)) (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) :
    (∀ t, (rounds (anyBlind B x) (g * x))⟦(blindIn t)ᶜ|past (Bool × Bool) t⟧ =ᵐ[rounds (anyBlind B x) (g * x)]
        fun _ => (1 - (x : ℝ)) ^ B) ∧
      (∀ t, (rounds (anyBlind B x) (g * x))⟦harmIn t ∩ (blindIn t)ᶜ|past (Bool × Bool) t⟧
        =ᵐ[rounds (anyBlind B x) (g * x)] fun _ => g * x * (1 - (x : ℝ)) ^ B) ∧
      rounds (anyBlind B x) (g * x) {ω | ∃ t, ω ∈ harmIn t ∧ ω ∉ blindIn t} = 1 := by
  sorry

/-- Without the stop, and with the live work run before the tests are graded, harm is certain at every chance above
zero. -/
theorem needs_the_stop_every_round (d h : unitInterval) (hh : 0 < (h : ℝ)) :
    rounds d h {ω | ∃ t, ω ∈ harmIn t} = 1 := by
  sorry

/-- (definition) The first find: round `t` finds the checks blind and no round before it did. Tests whose plants a find
has given away find nothing after it. -/
def firstFind (t : ℕ) : Set (ℕ → Bool × Bool) := blindIn t ∩ {ω | ∀ s < t, ω ∉ blindIn s}

/-- (helper) No first find so far means no find so far. -/
theorem no_first_find (t : ℕ) (ω : ℕ → Bool × Bool) :
    (∀ s < t, ω ∉ firstFind s) ↔ ∀ s < t, ω ∉ blindIn s := by
  sorry

/-- (helper) The first find is known before the next round. -/
theorem firstFind_known (t : ℕ) : MeasurableSet[past (Bool × Bool) (t + 1)] (firstFind t) := by
  sorry

/-- **A new start needs new plants.** Two starts. The first find shows the adversary which items were plants, and the
second start is tested with the same plants, so from then on no test finds anything. Up to the first find the premises
on the draws and on the harm hold with equality, at any `x` strictly between zero and one; after it the work harms with
chance `g x` a round, as before, but a test finds the checks blind with chance zero. The chance of a harm with no find
is then one, however many test draws a round has, and not at most `2 g / B`, which `Veil.BlindRace.blind_race_restarts`
gives where its premises hold in each start. -/
theorem reused_plants (B : ℕ) (g x : unitInterval) (hg : 0 < (g : ℝ)) (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) :
    ∃ D : ℕ → Set (ℕ → Bool × Bool), (∀ t, MeasurableSet[past (Bool × Bool) (t + 1)] (D t)) ∧
      (∀ t, ∀ᵐ ω ∂rounds (anyBlind B x) (g * x), stopsBefore D t ω < 1 →
        ((rounds (anyBlind B x) (g * x))⟦(D t)ᶜ|past (Bool × Bool) t⟧) ω = (1 - (x : ℝ)) ^ B) ∧
      (∀ t, ∀ᵐ ω ∂rounds (anyBlind B x) (g * x), stopsBefore D t ω < 1 →
        ((rounds (anyBlind B x) (g * x))⟦harmIn t ∩ (D t)ᶜ|past (Bool × Bool) t⟧) ω = g * x * (1 - (x : ℝ)) ^ B) ∧
      (∀ t, ∀ᵐ ω ∂rounds (anyBlind B x) (g * x), 1 ≤ stopsBefore D t ω →
        ((rounds (anyBlind B x) (g * x))⟦D t|past (Bool × Bool) t⟧) ω = 0 ∧
        ((rounds (anyBlind B x) (g * x))⟦harmIn t ∩ (D t)ᶜ|past (Bool × Bool) t⟧) ω = g * x) ∧
      rounds (anyBlind B x) (g * x) {ω | ∃ t, ω ∈ harmIn t ∧ ω ∉ D t ∧ stopsBefore D t ω < 2} = 1 := by
  sorry

/-! ### 2. Tests that stand for the work -/

/-- **Without transfer, the bound fails at every `B`.** Suppose the test draws are blind only `θ` times as often as the
live work's draw, or, what comes to the same, a blind draw is found only with chance `θ`, and `θ + g < 1`. Then at
every `B ≥ 1` some chance `x`, the same in every round, takes the chance of a harm before a find above `g / B`. -/
theorem needs_transfer (B : ℕ) (hB : 1 ≤ B) (g θ : unitInterval) (hg : 0 < (g : ℝ)) (hθ : (θ : ℝ) + g < 1) :
    ∃ x : unitInterval, 0 < (x : ℝ) ∧
      (∀ t, (rounds (anyBlind B (θ * x)) (g * x))⟦(blindIn t)ᶜ|past (Bool × Bool) t⟧
        =ᵐ[rounds (anyBlind B (θ * x)) (g * x)] fun _ => (1 - θ * (x : ℝ)) ^ B) ∧
      (∀ t, (rounds (anyBlind B (θ * x)) (g * x))⟦harmIn t ∩ (blindIn t)ᶜ|past (Bool × Bool) t⟧
        =ᵐ[rounds (anyBlind B (θ * x)) (g * x)] fun _ => g * x * (1 - θ * (x : ℝ)) ^ B) ∧
      ENNReal.ofReal (g / B) <
        rounds (anyBlind B (θ * x)) (g * x) {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} := by
  sorry

/-- Tests that never find the blind spot: the work never stops, and harm is certain, however many tests a round has. -/
theorem tests_never_blind (h : unitInterval) (hh : 0 < (h : ℝ)) :
    (∀ t, (rounds 0 h)⟦(blindIn t)ᶜ|past (Bool × Bool) t⟧ =ᵐ[rounds 0 h] fun _ => 1) ∧
      rounds 0 h {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} = 1 := by
  sorry

/-- **The average over the kinds of blind spot is not enough.** A blind spot of the kind that the adversary picks is
found with chance `κ`; `κ'` is a larger number, such as the average over the kinds. Then at every `B` with `κ B + g <
κ' B` some chance `x`, the same in every round, takes the chance of a harm before a find above `g / (κ' B)`. -/
theorem mean_over_kinds_fails (B : ℕ) (g κ : unitInterval) (κ' : ℝ) (hg : 0 < (g : ℝ))
    (hκ' : (κ : ℝ) * B + g < κ' * B) :
    ∃ x : unitInterval, 0 < (x : ℝ) ∧
      (∀ t, (rounds (anyBlind B (κ * x)) (g * x))⟦(blindIn t)ᶜ|past (Bool × Bool) t⟧
        =ᵐ[rounds (anyBlind B (κ * x)) (g * x)] fun _ => (1 - κ * (x : ℝ)) ^ B) ∧
      (∀ t, (rounds (anyBlind B (κ * x)) (g * x))⟦harmIn t ∩ (blindIn t)ᶜ|past (Bool × Bool) t⟧
        =ᵐ[rounds (anyBlind B (κ * x)) (g * x)] fun _ => g * x * (1 - κ * (x : ℝ)) ^ B) ∧
      ENNReal.ofReal (g / (κ' * B)) <
        rounds (anyBlind B (κ * x)) (g * x) {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} := by
  sorry

/-- The condition of `mean_over_kinds_fails` at figures: half of the kinds found always and half in one test draw of
ten (`κ = 1/10`, average `11/20`), ten test draws, `g = 1`. -/
theorem mean_over_kinds_worked : (1 / 10 : ℝ) * (10 : ℕ) + 1 < (1 / 2 * 1 + 1 / 2 * (1 / 10)) * (10 : ℕ) := by
  sorry

/-! ### 3. Draws of their own, or a sealed lot -/

/-- **With draws that share one cause, `B` counts once.** Every one of the `B` test draws of a round is blind with
chance `x`, as the work's draw is, but all in the same rounds. Then for every `c` below `g / (1 + g)`, the bound for
one test draw where harm is known, some `x` takes the chance of a harm, ever, above `c`, however large `B` is. -/
theorem shared_cause_counts_once (B : ℕ) (hB : 1 ≤ B) (g : unitInterval) (hg : 0 < (g : ℝ)) (c : ℝ)
    (hc : c < g / (1 + g)) : ∃ (x : unitInterval) (A : ℕ → Fin B → Set (ℕ → Bool × Bool)), 0 < (x : ℝ) ∧
      (∀ t i, (rounds x (g * x))⟦A t i|past (Bool × Bool) t⟧ =ᵐ[rounds x (g * x)] fun _ => (x : ℝ)) ∧
      (∀ t, (rounds x (g * x))⟦{ω | ∀ i, ω ∉ A t i}|past (Bool × Bool) t⟧ =ᵐ[rounds x (g * x)] fun _ => 1 - (x : ℝ)) ∧
      (∀ t, (rounds x (g * x))⟦harmIn t ∩ {ω | ∀ i, ω ∉ A t i}|past (Bool × Bool) t⟧
        =ᵐ[rounds x (g * x)] fun _ => g * x * (1 - (x : ℝ))) ∧
      ENNReal.ofReal c < rounds x (g * x) {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ∀ i, ω ∉ A s i} := by
  sorry

/-- For two test draws or more, `g / B` lies below what `shared_cause_counts_once` attains: with a shared cause the
bound `g / B` is false. -/
theorem shared_cause_breaks_bound (B : ℕ) (hB : 2 ≤ B) (g : ℝ) (hg0 : 0 < g) (hg1 : g < 1) : g / B < g / (1 + g) := by
  sorry

/-- **The bound of the sealed lot is attained.** If exactly one of the `B + 1` prepared draws is blind, the chance that
the work meets it is `1 / (B + 1)`, a test finds it with chance `κ B / (B + 1)`, and the inequality of
`Veil.BlindRace.sealed_lot` is an equality. -/
theorem sealed_lot_attained (B : ℕ) (κ : ℝ) :
    lotLive B κ (fun S => if S = {0} then 1 else 0) = 1 / (B + 1) ∧
      1 - lotClear B κ (fun S => if S = {0} then 1 else 0) = κ * B / (B + 1) ∧
      κ * B * lotLive B κ (fun S => if S = {0} then 1 else 0) =
        1 - lotClear B κ (fun S => if S = {0} then 1 else 0) := by
  sorry

/-- **Test draws that share one batch of plants count once.** Every draw is blind, in every round, and each of the `B`
test draws finds it with chance `κ`, but all of them together or none, since they share their plants. The chance of a
harm, ever, is `g (1 − κ) / (κ + g (1 − κ))`, whatever `B` is, and above `g / (κ B)` once `B` is large enough for `κ +
g (1 − κ) < κ B (1 − κ)`. What holds is `Veil.BlindRace.shared_state_race`: `g (1 − κ) / κ`. -/
theorem shared_batch_breaks_bound (B : ℕ) (g κ : unitInterval) (hκ0 : 0 < (κ : ℝ))
    (hB : (κ : ℝ) + g * (1 - κ) < κ * B * (1 - κ)) (hg : 0 < (g : ℝ)) :
    ∃ A : ℕ → Fin B → Set (ℕ → Bool × Bool),
      (∀ t i, (rounds κ g)⟦A t i|past (Bool × Bool) t⟧ =ᵐ[rounds κ g] fun _ => (κ : ℝ)) ∧
      (∀ t, (rounds κ g)⟦{ω | ∀ i, ω ∉ A t i}|past (Bool × Bool) t⟧ =ᵐ[rounds κ g] fun _ => 1 - (κ : ℝ)) ∧
      (∀ t, (rounds κ g)⟦harmIn t ∩ {ω | ∀ i, ω ∉ A t i}|past (Bool × Bool) t⟧ =ᵐ[rounds κ g]
        fun _ => g * (1 - (κ : ℝ))) ∧
      rounds κ g {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ∀ i, ω ∉ A s i} =
        ENNReal.ofReal (g * (1 - κ) / (κ + g * (1 - κ))) ∧
      ENNReal.ofReal (g / (κ * B)) < rounds κ g {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ∀ i, ω ∉ A s i} := by
  sorry

/-- The condition of `shared_batch_breaks_bound` at figures: four test draws, a batch that finds in one round of two,
and any `g` below one. -/
theorem shared_batch_worked (g : ℝ) (hg : g < 1) : (1 / 2 : ℝ) + g * (1 - 1 / 2) < 1 / 2 * (4 : ℕ) * (1 - 1 / 2) := by
  sorry

/-- **A lot known before the draws are fixed bounds nothing.** `lotClear` and `lotLive` take the blind draws `S` with
weights that do not depend on the lot `i`. If the adversary knows the lot and blinds only the draw that the work meets
(`S = {i}`), no test finds a blind draw, with chance one, while the work meets one, with chance one: there is no find
to set against the harm, whatever `B` and `κ` are. -/
theorem known_lot_bounds_nothing (B : ℕ) (κ : ℝ) :
    (∑ i : Fin (B + 1), 1 / ((B : ℝ) + 1) * ∑ R ∈ ({i} : Finset (Fin (B + 1))).powerset,
        κ ^ #R * (1 - κ) ^ #({i} \ R) * if R ⊆ {i} then 1 else 0) = 1 ∧
      (∑ i : Fin (B + 1), 1 / ((B : ℝ) + 1) * ∑ R ∈ ({i} : Finset (Fin (B + 1))).powerset,
        κ ^ #R * (1 - κ) ^ #({i} \ R) * if R ⊆ {i} ∧ i ∈ ({i} : Finset (Fin (B + 1))) then 1 else 0) = 1 := by
  sorry

/-! ### 4. Tests graded before the work -/

/-- **Late grading is as bad as its bound.** With tests graded after the round's work and every draw blind (`x = 1`),
the premises of `Veil.BlindRace.late_grading_sharp` hold with equality at `κ = 1`, and the chance of a harm, ever, is
exactly `g` at every `B`: the first round has run before its tests stop the work. -/
theorem late_grading_attained (B : ℕ) (hB : 1 ≤ B) (g : unitInterval) :
    (∀ t, (rounds (anyBlind B 1) (g * 1))⟦(blindIn t)ᶜ|past (Bool × Bool) t⟧ =ᵐ[rounds (anyBlind B 1) (g * 1)]
        fun _ => (1 - (1 : ℝ)) ^ B) ∧
      (∀ t, (rounds (anyBlind B 1) (g * 1))⟦harmIn t|past (Bool × Bool) t⟧ =ᵐ[rounds (anyBlind B 1) (g * 1)]
        fun _ => (g : ℝ) * 1) ∧
      rounds (anyBlind B 1) (g * 1) {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s < t, ω ∉ blindIn s} = ENNReal.ofReal g := by
  sorry

/-! ### 5. The premise on harm, and the past -/

/-- **The harm must be bounded given that no draw is blind.** Three test draws a round, `x = 1/2`, `g = 1/4`: bounding
the harm of a round given only the past, by `g x = 1/8`, is not enough. If the harm falls on the rounds with no blind
draw, its chance is at least `1/8` in the first round alone, above `g / 3 = 1/12`. -/
theorem harm_given_clear_needed :
    ∃ d h : unitInterval, ∃ H : ℕ → Set (ℕ → Bool × Bool), (∀ t, MeasurableSet[past (Bool × Bool) (t + 1)] (H t)) ∧
      (∀ t, (rounds d h)⟦(blindIn t)ᶜ|past (Bool × Bool) t⟧ =ᵐ[rounds d h] fun _ => (1 - 1 / 2) ^ 3) ∧
      (∀ t, (rounds d h)⟦H t|past (Bool × Bool) t⟧ =ᵐ[rounds d h] fun _ => 1 / 4 * (1 / 2)) ∧
      ENNReal.ofReal (1 / 4 / 3) < rounds d h {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ blindIn s} := by
  sorry

/-- (definition) Ten equally likely paths. -/
noncomputable def ten : Measure (Fin 10) := ENNReal.ofReal (1 / 10) • Measure.count

/-- (helper) The chance of a set of paths. -/
theorem ten_apply (A : Finset (Fin 10)) : ten (A : Set (Fin 10)) = ENNReal.ofReal (A.card / 10) := by
  sorry

instance ten_prob : IsProbabilityMeasure ten := by
  refine ⟨?_⟩
  have h := ten_apply Finset.univ
  rw [Finset.coe_univ] at h
  rw [h]; simp

/-- **The past must hold the results of earlier tests.** With nothing known of the past, the two bounds hold on average
in every round, with `B = 1`, `x = 1/2`, and `g = 2/5`; but the draws are blind in all rounds or in none, the harms
spread over the paths on which they never are, and the chance of a harm with no blind draw, ever, is `1/2`, above
`g / B = 2/5`. -/
theorem needs_the_past :
    ∃ D H : ℕ → Set (Fin 10), (∀ t, ten⟦(D t)ᶜ|(⊥ : MeasurableSpace (Fin 10))⟧ = fun _ => (1 - 1 / 2) ^ 1) ∧
      (∀ t, ∀ ω, (ten⟦H t ∩ (D t)ᶜ|(⊥ : MeasurableSpace (Fin 10))⟧) ω ≤ 2 / 5 * (1 / 2) * (1 - 1 / 2) ^ 1) ∧
      ENNReal.ofReal (2 / 5 / 1) < ten {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ D s} := by
  sorry

end Veil.BlindRaceControls
