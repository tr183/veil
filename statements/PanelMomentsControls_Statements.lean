/-
veil: release 57, controls for `Veil.PanelMoments` (after Propositions 7.3, 7.2, and 7.20a). STATEMENTS, 23 December
2026. Every proof here is `sorry`. The proof file `Veil/PanelMomentsControls.lean` repeats every statement word for
word. Helper lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing
each proof with `sorry`. -/
import Mathlib
import Veil.PanelMoments
import Veil.LateGradingControls

/-!
# Veil.PanelMomentsControls: the bounds are attained, and what the premises are for

1. `no_seats_remove_gap`: a mean gap `b` can stay at `b` for every number of seats. `net_gap_bounds_nothing`: one seat's
   pass rates on attempts and on plants can agree while all seats pass the same tenth of the attempts and, on plants,
   pass independently. `chord_attained`: a gap that is all or nothing attains `Veil.PanelMoments.mean_gap_chord`.
2. `pairs_attained`: for every `π₁` and `π₂` some law has them, meets the premises of `Veil.PanelMoments.pairs_certify`,
   and attains its bound, at every number of seats.
3. `hold_attained`: the premises of `Veil.PanelMoments.HoldRule` can be met at every `π < 1`, and the expected number of
   harms then equals the bound. `needs_size`: with `γ w` for every request in place of `γ` times what it carries, the
   charge fails. `needs_open_allotment`: it fails if the allotments follow the blind rounds that the adversary foresees.
   `needs_stay`: the bucket's account fails if a party is the adversary's only now and then. `needs_order`: it fails if
   a round's requests are decided together and the tokens taken afterwards.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal
open Veil.PanelMoments

namespace Veil.PanelMomentsControls

/-! ### 1. A model of seats: a state, and one number for each seat -/

/-- (definition) A state, a number in the unit interval, and one such number for each seat. -/
abbrev Draw (ι : Type*) := unitInterval × (ι → unitInterval)

/-- (definition) All numbers are drawn uniformly and independently. -/
noncomputable def draws (ι : Type*) [Fintype ι] : Measure (Draw ι) :=
  (volume : Measure unitInterval).prod (Measure.pi fun _ => volume)

instance draws_prob (ι : Type*) [Fintype ι] : IsProbabilityMeasure (draws ι) := by
  unfold draws; infer_instance

/-- (definition) What the state tells. -/
@[instance_reducible] def stateOf (ι : Type*) : MeasurableSpace (Draw ι) := MeasurableSpace.comap Prod.fst inferInstance

/-- (definition) Seat `i`'s verdict: its number and the state together lie in `C`. -/
def verdict {ι : Type*} (C : Set (unitInterval × unitInterval)) (i : ι) : Set (Draw ι) := {ω | (ω.1, ω.2 i) ∈ C}

/-- (helper) The state is part of all that happens. -/
theorem stateOf_le (ι : Type*) : stateOf ι ≤ (inferInstance : MeasurableSpace (Draw ι)) := by
  sorry

/-- (helper) A verdict is an event. -/
theorem verdict_event {ι : Type*} (C : Set (unitInterval × unitInterval)) (hC : MeasurableSet C) (i : ι) :
    MeasurableSet (verdict C i) := by
  sorry

/-- (helper) Given the state, the seats of a set all give the verdict with the product of their chances. -/
theorem verdicts_given {ι : Type*} [Fintype ι] (C : Set (unitInterval × unitInterval)) (hC : MeasurableSet C)
    (T : Finset ι) : (draws ι)⟦⋂ i ∈ T, verdict C i|stateOf ι⟧ =ᵐ[draws ι]
      fun ω => volume.real {u | (ω.1, u) ∈ C} ^ #T := by
  sorry

/-- (helper) One seat, given the state. -/
theorem verdict_given {ι : Type*} [Fintype ι] (C : Set (unitInterval × unitInterval)) (hC : MeasurableSet C) (i : ι) :
    (draws ι)⟦verdict C i|stateOf ι⟧ =ᵐ[draws ι] fun ω => volume.real {u | (ω.1, u) ∈ C} := by
  sorry

/-- (helper) Given the state, the seats' verdicts are independent. -/
theorem verdicts_indep {ι : Type*} [Fintype ι] (C : Set (unitInterval × unitInterval)) (hC : MeasurableSet C) :
    JointDraws.IndepGiven (stateOf ι) (fun i : ι => verdict C i) (draws ι) := by
  sorry

/-- (helper) The chance that the seats of a set all give the verdict is the mean of a power. -/
theorem verdicts_chance {ι : Type*} [Fintype ι] (C : Set (unitInterval × unitInterval)) (hC : MeasurableSet C)
    (T : Finset ι) : (draws ι).real (⋂ i ∈ T, verdict C i) =
      ∫ x : unitInterval, volume.real {u | (x, u) ∈ C} ^ #T := by
  sorry

/-- (helper) The mean of a quantity with two values. -/
theorem step_mean (σ : unitInterval) (a b : ℝ) :
    ∫ x : unitInterval, (if x < σ then a else b) = σ * a + (1 - σ) * b := by
  sorry

/-- (definition) The verdict "pass" of a seat that passes always in the states below `σ`, and with chance `ρ` else. -/
def passes (σ ρ : unitInterval) : Set (unitInterval × unitInterval) := {z | z.2 < if z.1 < σ then 1 else ρ}

/-- (helper) It is measurable. -/
theorem passes_event (σ ρ : unitInterval) : MeasurableSet (passes σ ρ) := by
  sorry

/-- (helper) Its chance given the state. -/
theorem passes_chance (σ ρ x : unitInterval) :
    volume.real {u | (x, u) ∈ passes σ ρ} = if x < σ then 1 else (ρ : ℝ) := by
  sorry

/-- **A gap that is all or nothing attains the chord bound (after Proposition 7.3).** A round is blind with chance `s`;
in a share `σ − s` of rounds more, every seat passes the attempt, a gap of `1 − ρ` over the chance `ρ` that plants
certify; in the rest each passes with chance `ρ`. The seats are independent given the state. All premises of
`Veil.PanelMoments.mean_gap_chord` hold, the mean gap is `Δ = (σ − s) (1 − ρ)`, and all `k` pass with chance exactly
`s + (1 − s) ρ ^ k + Δ (1 − ρ ^ k) / (1 − ρ)`. -/
theorem chord_attained {ι : Type*} [Fintype ι] (s σ ρ : unitInterval) (hs : s ≤ σ) (hρ : ρ < 1) :
    (draws ι).real {ω | ω.1 < s} = s ∧
      JointDraws.IndepGiven (stateOf ι) (fun i : ι => verdict (passes σ ρ) i) (draws ι) ∧
      (∀ i : ι, ∀ᵐ ω ∂draws ι, ω ∉ {ω : Draw ι | ω.1 < s} →
        ((draws ι)⟦verdict (passes σ ρ) i|stateOf ι⟧) ω =
          ρ + if ω.1 < s then 0 else if ω.1 < σ then 1 - (ρ : ℝ) else 0) ∧
      ∫ ω : Draw ι, (if ω.1 < s then 0 else if ω.1 < σ then 1 - (ρ : ℝ) else 0) ∂draws ι = (σ - s) * (1 - ρ) ∧
      (draws ι).real (⋂ i : ι, verdict (passes σ ρ) i) = s + (1 - s) * (ρ : ℝ) ^ Fintype.card ι +
        (σ - s) * (1 - ρ) * ((1 - (ρ : ℝ) ^ Fintype.card ι) / (1 - ρ)) := by
  sorry

/-- (helper) One event, asked of every seat of a set that is not empty. -/
theorem same_event {α Ω : Type*} (S : Finset α) (hS : S.Nonempty) (E : Set Ω) : ⋂ i ∈ S, E = E := by
  sorry

/-- **No number of seats removes a mean gap (after Proposition 7.3).** Every seat passes the attempt on one and the same
event, of chance `b`, and no seat ever passes a plant. Each seat's gap is `b`; every panel passes the attempt with
chance `b` and a plant never; and `b ^ k`, which the bound with `q̄ + b` in place of `q̄` would say at `q̄ = 0`, is
smaller. -/
theorem no_seats_remove_gap (b : unitInterval) (hb : 0 < b) (hb1 : b < 1) :
    (∀ (k : ℕ) (S : Finset (Fin k)), S.Nonempty →
      volume.real (⋂ i ∈ S, (fun _ => Set.Iio b : Fin k → Set unitInterval) i) = b ∧
      volume.real (⋂ i ∈ S, (fun _ => ∅ : Fin k → Set unitInterval) i) = 0) ∧
      volume.real (Set.Iio b ∩ (∅ : Set unitInterval)ᶜ) = b ∧ ∀ k, 2 ≤ k → (b : ℝ) ^ k < b := by
  sorry

/-- (helper) A coin comes up `false` with chance `1 − s`. -/
theorem coin_false (s : unitInterval) (t : ℕ) :
    (LedgerSpace.coins s).real {ω | ω t = false} = 1 - s := by
  sorry

/-- **One seat's net gap bounds nothing for a panel (after Proposition 7.3).** Every seat passes plants with chance
`1/10` and the attempt with chance `1/10`, a difference of zero. On plants the seats are independent, and `k` of them
pass together with chance `(1/10) ^ k`; the attempt passes all of them at once, with chance `1/10`. -/
theorem net_gap_bounds_nothing : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (A Pl : ℕ → Set Ω),
    IsProbabilityMeasure μ ∧ (∀ i, MeasurableSet (A i) ∧ MeasurableSet (Pl i)) ∧
      (∀ i, μ.real (A i) - μ.real (Pl i) = 0) ∧ (∀ i, μ.real (Pl i) = 1 / 10) ∧
      (∀ k, μ.real (⋂ i ∈ range k, Pl i) = (1 / 10) ^ k) ∧ ∀ k, 1 ≤ k → μ.real (⋂ i ∈ range k, A i) = 1 / 10 := by
  sorry

/-! ### 2. Pairs of seats -/

/-- (definition) The verdict "pass" on a plant of a drawn seat that is the adversary's if its number is below `q`, and
then catches every plant, and that passes plants as it passes attempts else. -/
def passesPlant (σ ρ q : unitInterval) : Set (unitInterval × unitInterval) := passes σ ρ ∩ {z | q ≤ z.2}

/-- (helper) It is measurable. -/
theorem passesPlant_event (σ ρ q : unitInterval) : MeasurableSet (passesPlant σ ρ q) := by
  sorry

/-- (helper) Its chance given the state. -/
theorem passesPlant_chance (σ ρ q x : unitInterval) (hq : q ≤ ρ) :
    volume.real {u | (x, u) ∈ passesPlant σ ρ q} = if x < σ then 1 - (q : ℝ) else ρ - q := by
  sorry

/-- **The bound from pairs of seats is attained (after Proposition 7.2).** For every `q̄ ≥ 0` and every `π₁` and `π₂`
with `π₂ ≥ π₁ ^ 2`, `π₁ < 1 − q̄`, and `t* ≥ 0`, there are seats that meet all premises of
`Veil.PanelMoments.pairs_certify`, adversarial with chance exactly `q̄`: one passes a plant with chance `π₁` and two
both do with chance `π₂`, and all pass the attempt with chance exactly `s* + (1 − s*) (q̄ + t*) ^ k`. -/
theorem pairs_attained {ι : Type*} [Fintype ι] (qbar π₁ π₂ : ℝ) (hq : 0 ≤ qbar) (hV : 0 ≤ spread π₁ π₂)
    (hc : π₁ < 1 - qbar) (ht : 0 ≤ lineStar qbar π₁ π₂) :
    ∃ V A Pl : ι → Set (Draw ι), (∀ i, MeasurableSet (V i) ∧ MeasurableSet (A i) ∧ MeasurableSet (Pl i)) ∧
      JointDraws.IndepGiven (stateOf ι) A (draws ι) ∧ JointDraws.IndepGiven (stateOf ι) Pl (draws ι) ∧
      (∀ i, (draws ι)⟦V i|stateOf ι⟧ =ᵐ[draws ι] fun _ => qbar) ∧
      (∀ i, A i ∩ (V i)ᶜ = Pl i ∩ (V i)ᶜ) ∧
      (∀ i j, (draws ι)⟦Pl i|stateOf ι⟧ =ᵐ[draws ι] (draws ι)⟦Pl j|stateOf ι⟧) ∧
      (∀ i, (draws ι).real (Pl i) = π₁) ∧ (∀ i j, i ≠ j → (draws ι).real (Pl i ∩ Pl j) = π₂) ∧
      (draws ι).real (⋂ i, A i) = shareStar qbar π₁ π₂ +
        (1 - shareStar qbar π₁ π₂) * (qbar + lineStar qbar π₁ π₂) ^ Fintype.card ι := by
  sorry

/-! ### 3. A count of refusals -/

/-- (helper) The sure event and the impossible one, given anything. -/
theorem cond_sure {Ω : Type*} {m mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ mΩ) :
    μ⟦(Set.univ : Set Ω)|m⟧ = (fun _ => (1 : ℝ)) ∧ μ⟦(∅ : Set Ω)|m⟧ = fun _ => (0 : ℝ) := by
  sorry

/-- (helper) A coin's chance of `true`, as a measure. -/
theorem coin_true (s : unitInterval) (t : ℕ) : LedgerSpace.coins s {ω | ω t = true} = ENNReal.ofReal s := by
  sorry

/-- (definition) One attempt in round `t`, its first request, as long as none was refused before: no coin before round
`t` came up `true`. -/
def tryOnce (t n : ℕ) : Set (ℕ → Bool) := if n = 0 then LateGradingControls.quiet t else ∅

/-- (helper) It is part of the history before the round. -/
theorem tryOnce_known (t n : ℕ) : MeasurableSet[BlindRace.past Bool t] (tryOnce t n) := by
  sorry

/-- (helper) Until the first refusal the bucket stays full. -/
theorem full_until_refused (g : ℕ → (ℕ → Bool) → ℝ≥0) (t : ℕ) (ω : ℕ → Bool) (h : ω ∈ LateGradingControls.quiet t) :
    tokens 1 g (fun t n => tryOnce t n ∩ {ω | ω t = true}) t ω = 1 := by
  sorry

/-- **The bound on a count of refusals is attained (after Proposition 7.20a).** One party makes one attempt a round
until the first refusal; each takes effect with chance `π = 1 − s`, any below one, and does harm if it does; no round is
blind, the bucket holds one token and gains none. All premises hold, and the expected number of harms is `κ = π / (1 −
π)`, exactly the bound of `Veil.PanelMoments.hold_number_ever`. -/
theorem hold_attained (s : unitInterval) (hs : 0 < s) : Real.toNNReal (1 - s) < 1 ∧
    HoldRule (ι := Unit) (LedgerSpace.coins s) 1 0 (Real.toNNReal (1 - s)) 0 1 1 (fun _ => ⊥)
      (fun t _ => BlindRace.past Bool t) (fun _ => ∅) (fun _ _ => Set.univ) (fun _ _ _ => 1) (fun _ => tryOnce)
      (fun _ => tryOnce) (fun _ t n => tryOnce t n ∩ {ω | ω t = false}) (fun _ t n => tryOnce t n ∩ {ω | ω t = true})
      (fun _ t n => tryOnce t n ∩ {ω | ω t = false}) (fun _ _ _ _ => 1) ∧
    ∑' t, ∑' _ : Unit, ∑' n, LedgerSpace.coins s (tryOnce t n ∩ {ω | ω t = false}) = kap (Real.toNNReal (1 - s)) ∧
    ∑' _ : ℕ, ((1 : ℝ≥0) : ℝ≥0∞) * ((0 : ℝ≥0) + kap (Real.toNNReal (1 - s)) * (0 : ℝ≥0)) *
        ∫⁻ _, ((1 : ℝ≥0) : ℝ≥0∞) ∂LedgerSpace.coins s +
      ((1 : ℝ≥0) : ℝ≥0∞) * kap (Real.toNNReal (1 - s)) * (1 : ℝ≥0) * (1 : ℝ≥0) *
        ∑' _ : Unit, LedgerSpace.coins s {ω | ∃ _ : ℕ, ω ∈ Set.univ} = kap (Real.toNNReal (1 - s)) := by
  sorry

/-- (definition) What the first two requests of the first round do in `needs_size`: `E n` for request `n`. -/
def firstTwo (E : ℕ → Set (ℕ → Bool)) (t n : ℕ) : Set (ℕ → Bool) := if t = 0 ∧ n < 2 then E n else ∅

/-- **What a request carries matters (after Proposition 7.20a).** Every round is blind, `s̄ = 1`; the one party is
allotted `1`, the largest request; it makes two attempts of `1/2` each, and both take effect. Each harms with chance
`1/2`, which is `γ w` at `γ = 1/2` and `w = 1`. All premises of `Veil.PanelMoments.HoldRule` but one hold at `γ = 1/2`:
they hold in full at `γ = 1`, and `γ` is in one alone, the chance of harm against `γ` times what the attempt carries.
With `γ w` there in its place, the chance of a harm in the round is `3/4`, above the charge `1/2` at `γ = 1/2`. -/
theorem needs_size : ∃ h : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1,
    HoldRule (ι := Unit) (LedgerSpace.coins ⟨1 / 2, h⟩) 1 1 0 0 1 1 (fun _ => ⊥) (fun _ n => BlindRace.past Bool n)
      (fun _ => Set.univ) (fun _ _ => Set.univ) (fun _ _ _ => 1) (fun _ => firstTwo fun _ => Set.univ)
      (fun _ => firstTwo fun _ => Set.univ) (fun _ => firstTwo fun _ => Set.univ) (fun _ _ _ => ∅)
      (fun _ => firstTwo fun n => {ω | ω n = true}) (fun _ _ _ _ => 1 / 2) ∧
    (∀ t n, ∀ᵐ ω ∂LedgerSpace.coins ⟨1 / 2, h⟩, ω ∈ firstTwo (fun _ => Set.univ) t n →
      ((LedgerSpace.coins ⟨1 / 2, h⟩)⟦firstTwo (fun n => {ω | ω n = true}) t n|BlindRace.past Bool n⟧) ω ≤
        1 / 2 * 1 * ((LedgerSpace.coins ⟨1 / 2, h⟩)⟦firstTwo (fun _ => Set.univ) t n|BlindRace.past Bool n⟧) ω) ∧
    LedgerSpace.coins ⟨1 / 2, h⟩ {ω | ∃ t < 1, ∃ _ : Unit, ∃ n, ω ∈ firstTwo (fun n => {ω | ω n = true}) t n} =
      ENNReal.ofReal (3 / 4) ∧
    ∑ _t ∈ range 1, ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ((1 : ℝ≥0) + kap 0 * (0 : ℝ≥0)) *
        ∫⁻ _, ((1 : ℝ≥0) : ℝ≥0∞) ∂LedgerSpace.coins ⟨1 / 2, h⟩ +
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) * kap 0 * (1 : ℝ≥0) * (1 : ℝ≥0) *
        ∑' _ : Unit, LedgerSpace.coins ⟨1 / 2, h⟩ {ω | ∃ t < 1, ω ∈ Set.univ} = ENNReal.ofReal (1 / 2) := by
  sorry

/-- (definition) What a round's first request does in `needs_open_allotment`: `E t`, and no other request is made. -/
def firstOnly (E : ℕ → Set (ℕ → Bool)) (t n : ℕ) : Set (ℕ → Bool) := if n = 0 then E t else ∅

/-- **The allotments may not follow the blind rounds (after Proposition 7.20a).** Each round is blind with chance `s`,
given what the bottleneck is taken to know, and the adversary foresees which. It is allotted `1` in the blind rounds and
nothing in the others, and makes one attempt in each blind round, which takes effect and harms. All premises of
`Veil.PanelMoments.HoldRule` hold, and `top t` is what the party is allotted; but `top t` is not part of what the
bottleneck is taken to know. The chance of a harm in the first round is `s`, above the charge `s ^ 2`. -/
theorem needs_open_allotment (s : unitInterval) (hs : 0 < s) (hs1 : s < 1) :
    HoldRule (ι := Unit) (LedgerSpace.coins s) 1 (Real.toNNReal s) 0 0 1 1 (fun _ => ⊥) (fun _ _ => inferInstance)
      (fun t => {ω | ω t = true}) (fun _ _ => Set.univ) (fun _ t ω => if ω t = true then 1 else 0)
      (fun _ => firstOnly fun t => {ω | ω t = true}) (fun _ => firstOnly fun t => {ω | ω t = true})
      (fun _ => firstOnly fun t => {ω | ω t = true}) (fun _ _ _ => ∅) (fun _ => firstOnly fun t => {ω | ω t = true})
      (fun _ _ _ _ => 1) ∧
    (LedgerSpace.coins s) {ω | ∃ t < 1, ∃ _ : Unit, ∃ n, ω ∈ firstOnly (fun t => {ω | ω t = true}) t n} =
      ENNReal.ofReal s ∧
    ∑ t ∈ range 1, ((1 : ℝ≥0) : ℝ≥0∞) * (Real.toNNReal s + kap 0 * (0 : ℝ≥0)) *
        ∫⁻ ω, ((if ω t = true then 1 else 0 : ℝ≥0) : ℝ≥0∞) ∂LedgerSpace.coins s +
      ((1 : ℝ≥0) : ℝ≥0∞) * kap 0 * (1 : ℝ≥0) * (1 : ℝ≥0) *
        ∑' _ : Unit, LedgerSpace.coins s {ω | ∃ t < 1, ω ∈ Set.univ} = ENNReal.ofReal (s ^ 2) ∧
    ENNReal.ofReal (s ^ 2) < ENNReal.ofReal s := by
  sorry

/-- **A party once the adversary's stays so (after Proposition 7.20a).** The bucket holds one token. A party is the
adversary's in the even rounds, and has one request refused in each; in the odd rounds it is honest, and gains one
token. The rule is kept in every round. In `2 N` rounds the refusals counted while it is the adversary's number `N`,
though the bound of `Veil.PanelMoments.bucket_account` would be one. -/
theorem needs_stay (N : ℕ) (hN : 1 ≤ N) (ω : Unit) :
    let g : ℕ → Unit → ℝ≥0 := fun t _ => if Even t then 0 else 1
    let R : ℕ → ℕ → Set Unit := fun t n => if Even t ∧ n = 0 then Set.univ else ∅
    let held : ℕ → Set Unit := fun t => if Even t then Set.univ else ∅
    (∀ t, refusals (R t) ω ≤ tokens 1 g R t ω) ∧
      ∑ t ∈ range (2 * N), (held t).indicator (refusals (R t)) ω = N ∧
      {ω | ∃ t < 2 * N, ω ∈ held t}.indicator (fun _ => ((1 : ℝ≥0) : ℝ≥0∞)) ω +
        ∑ t ∈ range (2 * N), (held t).indicator (fun ω => (g t ω : ℝ≥0∞)) ω = 1 := by
  sorry

/-- **The order matters (after Proposition 7.20a).** Two requests are decided together against a bucket of one token
that gains none: each takes effect with chance `1/10`, whatever the other does, and is refused else. If each that takes
effect harms, the chance of a harm is `19/100`, above the charge `κ = 1/9` that holds when they are decided one after
another. -/
theorem needs_order : ∃ h : (1 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1,
    (∀ n, (LedgerSpace.coins ⟨1 / 10, h⟩)⟦{ω | ω n = true}|BlindRace.past Bool n⟧
      =ᵐ[LedgerSpace.coins ⟨1 / 10, h⟩] fun _ => 1 / 10) ∧
    (LedgerSpace.coins ⟨1 / 10, h⟩).real {ω | ω 0 = true ∨ ω 1 = true} = 19 / 100 ∧
    ((kap (1 / 10) : ℝ≥0) : ℝ) = 1 / 9 ∧ (1 / 9 : ℝ) < 19 / 100 := by
  sorry

end Veil.PanelMomentsControls
