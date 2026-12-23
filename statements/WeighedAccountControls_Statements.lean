/-
veil: release 56, negative controls for `Veil.WeighedAccount` (Section 5). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/WeighedAccountControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.WeighedAccount
import Veil.BlindRace

/-!
# Veil.WeighedAccountControls: what each premise of the weighed account and of the weakened floor is for

Each control keeps the other premises and drops one.

1. The rate of the other end: if nothing else ends the world and the account is weighed at a stated `r > 0`, a harm that
   is certain can cost as little as one likes (`needs_the_rate`).
2. A harm needs its round to be reached (`needs_reached`).
3. The certificates are nested, for the bound by round `T` (`needs_nested`); the bound for all time does without.
4. The bottleneck knows whether the round is reached (`needs_known`).
5. The weighed sum is bounded on every path; a bound in the mean is not enough (`needs_every_path`).
6. For allotments that adapt, the rate must hold given the past, not on average (`needs_rate_given_past`); for
   allotments fixed in advance the average is enough (`Veil.WeighedAccount.weighed_account_fixed`).
7. The weakened floor is attained by independent rounds (`floor_attained`). If the other end comes before the harm in
   its round, the chance is lower, `q (1 − r) / (q + r − q r)` (`other_end_first`). The chance of a harm must be given
   that the round is reached, not on average (`floor_needs_reached`).
8. Failing closed bounds all time only by ending the work: if work starts again after every repair, a missed failure is
   certain at every share `ζ > 0` (`unlimited_starts`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.WeighedAccount Veil.BlindRace

namespace Veil.WeighedAccountControls

section General

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) The chance of the certain event, given anything. -/
theorem cond_univ [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (ω : Ω) :
    (μ⟦(Set.univ : Set Ω)|m⟧) ω = 1 := by
  sorry

/-- (helper) The chance of the empty event, given anything. -/
theorem cond_empty (m : MeasurableSpace Ω) (ω : Ω) : (μ⟦(∅ : Set Ω)|m⟧) ω = 0 := by
  sorry

/-- (definition) A harm that comes for certain in round `n`, and only then. -/
def lateHarm (Ω : Type*) (n t : ℕ) : Set Ω := {_ω | t = n}

/-- (helper) Its chance in each round, given anything, and ever. -/
theorem lateHarm_facts [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (n : ℕ) :
    (∀ t, MeasurableSet (lateHarm Ω n t)) ∧
    (∀ t, ∀ ω, (μ⟦lateHarm Ω n t|F t⟧) ω = if t = n then 1 else 0) ∧ μ (⋃ t, lateHarm Ω n t) = 1 := by
  sorry

/-- (helper) What it costs in the weighed account. -/
theorem lateHarm_cost (r : ℝ) (hr : r ≤ 1) (n T : ℕ) :
    ∑ t ∈ range T, (1 - r) ^ t * (if t = n then (1 : ℝ) else 0) ≤ (1 - r) ^ n := by
  sorry

/-! ### 1. The rate of the other end -/

/-- **The rate must be true.** On any probability space where nothing else ends the world, let the account be weighed at
a stated `r`. A harm that comes for certain in round `n` is charged in full, `1`, in its round, and its weighed cost is
`(1 − r) ^ n`, which is as small as one likes if `r > 0`. So a rate stated above the true one breaks the bound at every
`L₀ > 0`. -/
theorem needs_the_rate [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (r L₀ : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hL₀ : 0 < L₀) :
    ∃ (H : ℕ → Set Ω) (a : ℕ → ℝ), (∀ t, MeasurableSet (H t)) ∧ (∀ t, 0 ≤ a t) ∧
      (∀ t, ∀ᵐ ω ∂μ, (μ⟦H t|F t⟧) ω ≤ a t) ∧ (∀ T, ∑ t ∈ range T, (1 - r) ^ t * a t ≤ L₀) ∧
      μ (⋃ t, H t) = 1 := by
  sorry

/-! ### 2. A harm needs its round to be reached -/

/-- **A harm that comes after the end.** The world ends after round `0` for certain, so the premise on the other end
holds at every `r ≤ 1`. If a harm can come in a round that is not reached, a certain one costs `(1 − r) ^ n` as before.
-/
theorem needs_reached [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (r L₀ : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hL₀ : 0 < L₀) :
    ∃ (E H : ℕ → Set Ω) (a : ℕ → ℝ), E 0 = Set.univ ∧ (∀ t, MeasurableSet[F t] (E t)) ∧
      (∀ t, ∀ᵐ ω ∂μ, (μ⟦E (t + 1)|F t⟧) ω ≤ (1 - r) * (E t).indicator (fun _ => 1) ω) ∧
      (∀ t, MeasurableSet (H t)) ∧ (∀ t, 0 ≤ a t) ∧
      (∀ t, ∀ᵐ ω ∂μ, (μ⟦H t|F t⟧) ω ≤ a t) ∧ (∀ T, ∑ t ∈ range T, (1 - r) ^ t * a t ≤ L₀) ∧
      μ (⋃ t, H t) = 1 := by
  sorry

/-! ### 3. Nested certificates -/

/-- **Certificates that fail and hold again.** The certificates fail in round `0`, where the harm comes for certain, and
hold from round `1` on. No allotment is spent, and the chance that they fail at round `1` is zero; the harm by round `1`
is certain. So the bound by round `T` needs a failure to last. -/
theorem needs_nested [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) :
    ∃ H G : ℕ → Set Ω, (∀ t, MeasurableSet (H t)) ∧ (∀ t, MeasurableSet (G t)) ∧
      (∀ t, ∀ᵐ ω ∂μ, (μ⟦H t ∩ G t|F t⟧) ω ≤ 0) ∧ μ (G 1)ᶜ = 0 ∧ μ (⋃ t ∈ range 1, H t) = 1 := by
  sorry

end General

/-! ### 4. The bottleneck knows whether the round is reached -/

/-- (definition) One half, as a chance. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- (helper) A fair coin. -/
theorem fair_coin (b : Bool) : (coin half).real {b} = 1 / 2 := by
  sorry

/-- (definition) The world that a fair coin ends after round `0`: round `0` is reached, round `1` if the coin shows
`true`, and no later round. -/
def coinWorld (t : ℕ) : Set Bool := {b | t = 0 ∨ (t = 1 ∧ b = true)}

/-- (helper) Its rounds. -/
theorem coinWorld_rounds : coinWorld 0 = Set.univ ∧ coinWorld 1 = {true} ∧ ∀ t, coinWorld (t + 2) = ∅ := by
  sorry

/-- **A bottleneck that does not know whether the round is reached.** It observes nothing. A fair coin ends the world
after round `0`, so the rate is `r = 1/2`, given the past as it sees it. A harm comes in round `1` if that round is
reached. Seen from the bottleneck its chance is `1/2`, so its allotment is `1/2` and its weighed cost `1/4`; and its
chance is `1/2`. -/
theorem needs_known :
    let F : Filtration ℕ (inferInstance : MeasurableSpace Bool) := ⊥
    coinWorld 0 = Set.univ ∧
    (∀ t, ∀ᵐ ω ∂coin half, ((coin half)⟦coinWorld (t + 1)|F t⟧) ω ≤
      (1 - 1 / 2) * (coinWorld t).indicator (fun _ => 1) ω) ∧
    ∃ (H : ℕ → Set Bool) (a : ℕ → ℝ), (∀ t, MeasurableSet (H t)) ∧ (∀ t, H t ⊆ coinWorld t) ∧ (∀ t, 0 ≤ a t) ∧
      (∀ t, ∀ᵐ ω ∂coin half, ((coin half)⟦H t|F t⟧) ω ≤ a t) ∧
      (∀ T, ∑ t ∈ range T, (1 - 1 / 2) ^ t * a t ≤ 1 / 4) ∧ (coin half).real (⋃ t, H t) = 1 / 2 := by
  sorry

/-! ### 5. The weighed sum on every path -/

/-- (helper) Nothing, and then the coin. -/
@[instance_reducible]
def seenBy : ℕ → MeasurableSpace Bool
  | 0 => ⊥
  | _ + 1 => inferInstance

/-- (definition) What a bottleneck has observed that sees the coin after round `0`. -/
def seen : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq := seenBy
  mono' := fun s t h => by
    rcases s with _ | s
    · exact bot_le (a := seenBy t)
    · rcases t with _ | t
      · exact absurd h (Nat.not_succ_le_zero s)
      · exact le_refl (seenBy (s + 1))
  le' := fun t => by
    rcases t with _ | t
    · exact bot_le (a := (inferInstance : MeasurableSpace Bool))
    · exact le_refl (inferInstance : MeasurableSpace Bool)

/-- **A bound in the mean is not enough.** The same world, seen: the bottleneck knows before round `1` whether that
round is reached. A harm comes in round `1` whenever it is reached. Its allotment is `1` if the round is reached and `0`
otherwise; the weighed sum is `1/2` on one path and `0` on the other, `1/4` in the mean, and the chance of the harm is
`1/2`. So `∑ (1 − r) ^ t a t ≤ L₀` is needed on every path. -/
theorem needs_every_path :
    coinWorld 0 = Set.univ ∧ (∀ t, MeasurableSet[seen t] (coinWorld t)) ∧
    (∀ t, ∀ᵐ ω ∂coin half, ((coin half)⟦coinWorld (t + 1)|seen t⟧) ω ≤
      (1 - 1 / 2) * (coinWorld t).indicator (fun _ => 1) ω) ∧
    ∃ (H : ℕ → Set Bool) (a : ℕ → Bool → ℝ), (∀ t, MeasurableSet (H t)) ∧ (∀ t, H t ⊆ coinWorld t) ∧
      (∀ t ω, 0 ≤ a t ω) ∧ (∀ t, StronglyMeasurable[seen t] (a t)) ∧
      (∀ t, ∀ᵐ ω ∂coin half, ((coin half)⟦H t|seen t⟧) ω ≤ a t ω) ∧
      (∀ T, ∫ ω, ∑ t ∈ range T, (1 - 1 / 2) ^ t * a t ω ∂coin half ≤ 1 / 4) ∧
      (coin half).real (⋃ t, H t) = 1 / 2 := by
  sorry

/-! ### 6. The rate given the past -/

/-- (definition) The outcomes of rounds `0, …, t`: what is known before round `t` when the first coin is known from the
start. -/
def pastFrom : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool × Bool)) where
  seq t := past (Bool × Bool) (t + 1)
  mono' := fun _ _ h => (past (Bool × Bool)).mono (Nat.succ_le_succ h)
  le' := fun t => (past (Bool × Bool)).le (t + 1)

/-- (definition) The world that a fair coin ends after round `0`, on the space of independent rounds. -/
def knownWorld (t : ℕ) : Set (ℕ → Bool × Bool) := {ω | t = 0 ∨ (t = 1 ∧ ω ∈ blindIn 0)}

/-- **For allotments that adapt, the rate must hold given the past.** A fair coin decides whether round `1` is reached,
and no later round is; so on average round `t + 1` is reached with half the chance of round `t`. The bottleneck knows
the coin from the start. If round `1` will not be reached it allots `1/2` to round `0`, where a harm comes with that
chance; if it will be, it allots `1` to round `1`, where the harm is then certain. On every path the weighed sum is
`1/2`, and the chance of a harm is `3/4`. -/
theorem needs_rate_given_past :
    knownWorld 0 = Set.univ ∧ (∀ t, MeasurableSet[pastFrom t] (knownWorld t)) ∧
    (∀ t, (rounds half half).real (knownWorld (t + 1)) ≤ (1 - 1 / 2) * (rounds half half).real (knownWorld t)) ∧
    ∃ (H : ℕ → Set (ℕ → Bool × Bool)) (a : ℕ → (ℕ → Bool × Bool) → ℝ), (∀ t, MeasurableSet (H t)) ∧
      (∀ t, H t ⊆ knownWorld t) ∧ (∀ t ω, 0 ≤ a t ω) ∧ (∀ t, StronglyMeasurable[pastFrom t] (a t)) ∧
      (∀ t, ∀ᵐ ω ∂rounds half half, ((rounds half half)⟦H t|pastFrom t⟧) ω ≤ a t ω) ∧
      (∀ T ω, ∑ t ∈ range T, (1 - 1 / 2) ^ t * a t ω ≤ 1 / 2) ∧
      (rounds half half).real (⋃ t, H t) = 3 / 4 := by
  sorry

/-! ### 7. The weakened floor -/

/-- (helper) A harm in a round that is reached, on the space of independent rounds: the first round that brings either
end brings a harm. -/
theorem reached_iff (H X : Set (Bool × Bool)) (ω : ℕ → Bool × Bool) (t : ℕ) :
    ω ∈ reached (fun s => {ω | ω s ∈ H}) (fun s => {ω | ω s ∈ X}) t ↔ ∀ s < t, ω s ∉ H ∪ X := by
  sorry

/-- **The floor is attained.** Let every round bring a harm with chance `q` and another end with chance `r`,
independently of each other and of the past, the harm counting where both come. Then the chance that a harm comes in a
round that is reached is exactly `q / (q + r − q r)`. -/
theorem floor_attained (q r : unitInterval) (hq : 0 < (q : ℝ)) :
    (∀ t, (rounds r q)⟦harmIn t|past (Bool × Bool) t⟧ =ᵐ[rounds r q] fun _ => (q : ℝ)) ∧
    (∀ t, (rounds r q)⟦blindIn t|past (Bool × Bool) t⟧ =ᵐ[rounds r q] fun _ => (r : ℝ)) ∧
    (rounds r q).real {ω | ∃ t, ω ∈ harmIn t ∧ ω ∈ reached harmIn blindIn t} = q / (q + r - q * r) := by
  sorry

/-- **If the other end comes first in its round, the floor is lower.** In the same rounds, let a harm count only where
no other end has come by the end of its round. The chance of a harm, ever, is `q (1 − r) / (q + r − q r)`, below the
floor if `0 < r`. So the floor reads `q` as the chance of a harm in a round that is reached, whatever else that round
brings. -/
theorem other_end_first (q r : unitInterval) (hq : 0 < (q : ℝ)) (hr : 0 < (r : ℝ)) :
    (rounds r q).real {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} = q * (1 - r) / (q + r - q * r) ∧
    (q : ℝ) * (1 - r) / (q + r - q * r) < q / (q + r - q * r) := by
  sorry

/-- **The chance of a harm must be given that the round is reached.** A fair coin decides once for all: if it shows
`true`, every round would harm, and if not, none does. Nothing else ends the world. In every round the chance of a harm
is `1/2`, on average, and the chance of a harm, ever, is `1/2` and not one: once round `0` has passed without a harm,
none comes. -/
theorem floor_needs_reached :
    ∃ H X : ℕ → Set Bool, (∀ t, (coin half).real (H t) = 1 / 2) ∧ (∀ t, X t = ∅) ∧
      (coin half).real {ω | ∃ t, ω ∈ H t ∧ ω ∈ reached H X t} = 1 / 2 ∧
      (1 / 2 : ℝ) / (1 / 2 + 0 - 1 / 2 * 0) = 1 := by
  sorry

/-! ### 8. Failing closed -/

/-- **Work that starts again after every repair.** In every round the structure fails with chance `p`, and a failure
goes unnoticed with chance `ζ`, independently of the past. If work goes on after every failure, a missed failure comes
sooner or later, with chance one, however small `p` and `ζ` are. -/
theorem unlimited_starts (ζ p : unitInterval) (hζ : 0 < (ζ : ℝ)) (hp : 0 < (p : ℝ)) :
    rounds ζ p {ω | ∃ t, ω ∈ harmIn t ∧ ω ∈ blindIn t} = 1 := by
  sorry

end Veil.WeighedAccountControls
