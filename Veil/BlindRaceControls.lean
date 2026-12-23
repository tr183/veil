/-
veil: release 56, negative controls for `Veil.BlindRace` (Proposition 8.13). PROOFS, 23 December 2026.
The statements are those of statements/BlindRaceControls_Statements.lean, word for word. Helper lemmas carry docstrings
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
  have h1 := first_value ((coin d).prod (coin h)) E E (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
    subset_rfl
  have h2 : ((coin d).prod (coin h)) E ≠ 0 := fun h0 => by
    rw [measureReal_def, h0] at hE; simp at hE
  rw [ENNReal.div_self h2 (measure_ne_top _ _)] at h1
  refine le_antisymm prob_le_one (h1.symm.le.trans (measure_mono ?_))
  rintro ω ⟨t, ht, _⟩
  exact ⟨t, ht⟩

/-- **Without the stop, harm is certain.** Work that goes on after a blind draw, or starts again after each without
limit: the premises on the draws and on the harm hold with equality, at any fixed `x` strictly between zero and one and
at every number `B` of test draws, and the chance of a harm through a blind round, ever, is one. -/
theorem needs_the_stop (B : ℕ) (g x : unitInterval) (hg : 0 < (g : ℝ)) (hx0 : 0 < (x : ℝ)) (hx1 : (x : ℝ) < 1) :
    (∀ t, (rounds (anyBlind B x) (g * x))⟦(blindIn t)ᶜ|past (Bool × Bool) t⟧ =ᵐ[rounds (anyBlind B x) (g * x)]
        fun _ => (1 - (x : ℝ)) ^ B) ∧
      (∀ t, (rounds (anyBlind B x) (g * x))⟦harmIn t ∩ (blindIn t)ᶜ|past (Bool × Bool) t⟧
        =ᵐ[rounds (anyBlind B x) (g * x)] fun _ => g * x * (1 - (x : ℝ)) ^ B) ∧
      rounds (anyBlind B x) (g * x) {ω | ∃ t, ω ∈ harmIn t ∧ ω ∉ blindIn t} = 1 := by
  have h1 : 1 - (anyBlind B x : ℝ) = (1 - (x : ℝ)) ^ B := sub_sub_cancel _ _
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · simpa only [h1] using rounds_none_blind (anyBlind B x) (g * x) t
  · simpa only [h1, Set.Icc.coe_mul] using rounds_harm_none_blind (anyBlind B x) (g * x) t
  · refine ever_certain _ _ ({p | p.2 = true} ∩ {p | p.1 = true}ᶜ) ?_
    rw [(pair_chance _ _).2.2.2, h1, Set.Icc.coe_mul]
    exact mul_pos (mul_pos hg hx0) (pow_pos (by linarith) B)

/-- Without the stop, and with the live work run before the tests are graded, harm is certain at every chance above
zero. -/
theorem needs_the_stop_every_round (d h : unitInterval) (hh : 0 < (h : ℝ)) :
    rounds d h {ω | ∃ t, ω ∈ harmIn t} = 1 := by
  refine ever_certain d h {p | p.2 = true} ?_
  rw [(pair_chance d h).2.2.1]; exact hh

/-- (definition) The first find: round `t` finds the checks blind and no round before it did. Tests whose plants a find
has given away find nothing after it. -/
def firstFind (t : ℕ) : Set (ℕ → Bool × Bool) := blindIn t ∩ {ω | ∀ s < t, ω ∉ blindIn s}

/-- (helper) No first find so far means no find so far. -/
theorem no_first_find (t : ℕ) (ω : ℕ → Bool × Bool) :
    (∀ s < t, ω ∉ firstFind s) ↔ ∀ s < t, ω ∉ blindIn s := by
  constructor
  · intro h s
    induction s using Nat.strong_induction_on with
    | _ s ih => exact fun hs hb => h s hs ⟨hb, fun u hu => ih u hu (hu.trans hs)⟩
  · exact fun h s hs hf => h s hs hf.1

/-- (helper) The first find is known before the next round. -/
theorem firstFind_known (t : ℕ) : MeasurableSet[past (Bool × Bool) (t + 1)] (firstFind t) := by
  exact (blindIn_known t).inter ((past (Bool × Bool)).mono (Nat.le_succ t) _ (running_known _ _ blindIn_known t))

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
  set ν := rounds (anyBlind B x) (g * x) with hν
  have h1 : 1 - (anyBlind B x : ℝ) = (1 - (x : ℝ)) ^ B := sub_sub_cancel _ _
  have hm := (past (Bool × Bool)).le
  have hmb : ∀ t, MeasurableSet (blindIn t) := fun t => hm _ _ (blindIn_known t)
  have hmh : ∀ t, MeasurableSet (harmIn t) := fun t => hm _ _ (harmIn_known t)
  have hmf : ∀ t, MeasurableSet (firstFind t) := fun t => hm _ _ (firstFind_known t)
  have hJ : ∀ t, MeasurableSet[past (Bool × Bool) t] {ω | ∀ s < t, ω ∉ blindIn s} := running_known _ _ blindIn_known
  have hlt : ∀ t ω, stopsBefore firstFind t ω < 1 ↔ ω ∈ {ω | ∀ s < t, ω ∉ blindIn s} := fun t ω => by
    rw [Nat.lt_one_iff, stopsBefore_eq_zero]; exact no_first_find t ω
  have hon : ∀ t, firstFind t ∩ {ω | ∀ s < t, ω ∉ blindIn s} = blindIn t ∩ {ω | ∀ s < t, ω ∉ blindIn s} := fun t => by
    unfold firstFind; rw [Set.inter_assoc, Set.inter_self]
  have hoff : ∀ t, firstFind t ∩ {ω | ∀ s < t, ω ∉ blindIn s}ᶜ = ∅ ∩ {ω | ∀ s < t, ω ∉ blindIn s}ᶜ := fun t => by
    unfold firstFind; rw [Set.inter_assoc, Set.inter_compl_self]; simp
  refine ⟨firstFind, firstFind_known, fun t => ?_, fun t => ?_, fun t => ?_, ?_⟩
  · filter_upwards [cond_local (μ := ν) (firstFind t)ᶜ (blindIn t)ᶜ _ (hmf t).compl (hmb t).compl (hJ t) (by
      ext ω; have := Set.ext_iff.1 (hon t) ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff] at this ⊢; tauto),
      rounds_none_blind (anyBlind B x) (g * x) t] with ω h2 h3 hω
    rw [h2 ((hlt t ω).1 hω), h3, h1]
  · filter_upwards [cond_local (μ := ν) (harmIn t ∩ (firstFind t)ᶜ) (harmIn t ∩ (blindIn t)ᶜ) _
      ((hmh t).inter (hmf t).compl) ((hmh t).inter (hmb t).compl) (hJ t) (by
      ext ω; have := Set.ext_iff.1 (hon t) ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff] at this ⊢; tauto),
      rounds_harm_none_blind (anyBlind B x) (g * x) t] with ω h2 h3 hω
    rw [h2 ((hlt t ω).1 hω), h3, h1, Set.Icc.coe_mul]
  · filter_upwards [cond_local (μ := ν) (firstFind t) ∅ _ (hmf t) MeasurableSet.empty (hJ t).compl (hoff t),
      cond_local (μ := ν) (harmIn t ∩ (firstFind t)ᶜ) (harmIn t) _ ((hmh t).inter (hmf t).compl) (hmh t)
        (hJ t).compl (by
      ext ω; have := Set.ext_iff.1 (hoff t) ω
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false] at this ⊢; tauto),
      rounds_harm (anyBlind B x) (g * x) t] with ω h2 h3 h4 hω
    have h5 : ω ∈ {ω | ∀ s < t, ω ∉ blindIn s}ᶜ := fun h => absurd ((hlt t ω).2 h) (by omega)
    refine ⟨?_, by rw [h3 h5, h4, Set.Icc.coe_mul]⟩
    rw [h2 h5]; simp
  · have h2 : ∀ ω t, stopsBefore firstFind t ω ≤ 1 := by
      intro ω t
      induction t with
      | zero => simp [stopsBefore]
      | succ t ih =>
        rw [stopsBefore_succ]
        by_cases h : ω ∈ firstFind t
        · rw [(stopsBefore_eq_zero firstFind t ω).2 ((no_first_find t ω).2 h.2), Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact ih
    refine le_antisymm prob_le_one ?_
    rw [← (needs_the_stop B g x hg hx0 hx1).2.2]
    refine measure_mono ?_
    rintro ω ⟨t, h3, h4⟩
    exact ⟨t, h3, fun h => h4 h.1, by have := h2 ω t; omega⟩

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
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hb : (0 : ℝ) ≤ B * θ := mul_nonneg (by linarith) θ.2.1
  have hc : (g : ℝ) / B < g / (B * θ + g) :=
    div_lt_div_of_pos_left hg (by linarith) (by nlinarith [θ.2.1])
  obtain ⟨x, hx0, _, hx⟩ := small_chance (B * θ) g (g / B) hb hg hc
  have h1 : 1 - (anyBlind B (θ * x) : ℝ) = (1 - θ * (x : ℝ)) ^ B := by
    have : (anyBlind B (θ * x) : ℝ) = 1 - (1 - ((θ * x : unitInterval) : ℝ)) ^ B := rfl
    rw [this, sub_sub_cancel, Set.Icc.coe_mul]
  refine ⟨x, hx0, fun t => ?_, fun t => ?_, ?_⟩
  · simpa only [h1] using rounds_none_blind (anyBlind B (θ * x)) (g * x) t
  · simpa only [h1, Set.Icc.coe_mul] using rounds_harm_none_blind (anyBlind B (θ * x)) (g * x) t
  · refine rounds_value_gt _ _ (B * θ) g x (g / B) hb hg hx0 (Set.Icc.coe_mul g x) ?_ (by positivity) hx
    refine (anyBlind_le B (θ * x)).trans (le_of_eq ?_)
    rw [Set.Icc.coe_mul]; ring

/-- Tests that never find the blind spot: the work never stops, and harm is certain, however many tests a round has. -/
theorem tests_never_blind (h : unitInterval) (hh : 0 < (h : ℝ)) :
    (∀ t, (rounds 0 h)⟦(blindIn t)ᶜ|past (Bool × Bool) t⟧ =ᵐ[rounds 0 h] fun _ => 1) ∧
      rounds 0 h {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} = 1 := by
  refine ⟨fun t => ?_, ?_⟩
  · simpa using rounds_none_blind 0 h t
  · rw [rounds_value]
    simp [hh.ne']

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
  have h1 : (0 : ℝ) ≤ κ * B := mul_nonneg κ.2.1 (Nat.cast_nonneg B)
  exact least_bound B κ g hg _ (div_lt_div_of_pos_left hg (by linarith) hκ')

/-- The condition of `mean_over_kinds_fails` at figures: half of the kinds found always and half in one test draw of
ten (`κ = 1/10`, average `11/20`), ten test draws, `g = 1`. -/
theorem mean_over_kinds_worked : (1 / 10 : ℝ) * (10 : ℕ) + 1 < (1 / 2 * 1 + 1 / 2 * (1 / 10)) * (10 : ℕ) := by
  norm_num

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
  have hc' : max c 0 < (g : ℝ) / (1 + g) := max_lt hc (by have := g.2.1; positivity)
  obtain ⟨x, hx0, _, hx⟩ := small_chance 1 g (max c 0) zero_le_one hg hc'
  have hi : ∀ t, {ω : ℕ → Bool × Bool | ∀ _i : Fin B, ω ∉ blindIn t} = (blindIn t)ᶜ := fun t =>
    Set.ext fun ω => ⟨fun h => h ⟨0, hB⟩, fun h _ => h⟩
  refine ⟨x, fun t _ => blindIn t, hx0, fun t _ => rounds_blind x (g * x) t, fun t => ?_, fun t => ?_, ?_⟩
  · rw [hi]; exact rounds_none_blind x (g * x) t
  · rw [hi]; simpa only [Set.Icc.coe_mul] using rounds_harm_none_blind x (g * x) t
  · have h1 : {ω : ℕ → Bool × Bool | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ∀ _i : Fin B, ω ∉ blindIn s} =
        {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} :=
      Set.ext fun ω => ⟨fun ⟨t, h2, h3⟩ => ⟨t, h2, fun s hs => h3 s hs ⟨0, hB⟩⟩,
        fun ⟨t, h2, h3⟩ => ⟨t, h2, fun s hs _ => h3 s hs⟩⟩
    rw [h1]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (le_max_left c 0))
      (rounds_value_gt x (g * x) 1 g x (max c 0) zero_le_one hg hx0 (Set.Icc.coe_mul g x) (one_mul _).ge
        (le_max_right c 0) hx)

/-- For two test draws or more, `g / B` lies below what `shared_cause_counts_once` attains: with a shared cause the
bound `g / B` is false. -/
theorem shared_cause_breaks_bound (B : ℕ) (hB : 2 ≤ B) (g : ℝ) (hg0 : 0 < g) (hg1 : g < 1) : g / B < g / (1 + g) := by
  have h2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  exact div_lt_div_of_pos_left hg0 (by linarith) (by linarith)

/-- **The bound of the sealed lot is attained.** If exactly one of the `B + 1` prepared draws is blind, the chance that
the work meets it is `1 / (B + 1)`, a test finds it with chance `κ B / (B + 1)`, and the inequality of
`Veil.BlindRace.sealed_lot` is an equality. -/
theorem sealed_lot_attained (B : ℕ) (κ : ℝ) :
    lotLive B κ (fun S => if S = {0} then 1 else 0) = 1 / (B + 1) ∧
      1 - lotClear B κ (fun S => if S = {0} then 1 else 0) = κ * B / (B + 1) ∧
      κ * B * lotLive B κ (fun S => if S = {0} then 1 else 0) =
        1 - lotClear B κ (fun S => if S = {0} then 1 else 0) := by
  have hB1 : (B : ℝ) + 1 ≠ 0 := by positivity
  have h1 : lotLive B κ (fun S => if S = {0} then 1 else 0) = 1 / (B + 1) := by
    unfold lotLive
    rw [sum_eq_single {0} (fun S _ hS => by simp [hS]) fun h => absurd (mem_univ _) h, Fin.sum_univ_succ]
    have h2 : ∑ R ∈ ({0} : Finset (Fin (B + 1))).powerset, κ ^ #R * (1 - κ) ^ #({0} \ R) *
        (if R ⊆ {0} ∧ (0 : Fin (B + 1)) ∈ ({0} : Finset (Fin (B + 1))) then (1 : ℝ) else 0) = 1 := by
      simp only [Finset.mem_singleton, and_true]
      rw [unfound_chance]; simp
    rw [h2]
    simp [Fin.succ_ne_zero]
  have h2 : 1 - lotClear B κ (fun S => if S = {0} then 1 else 0) = κ * B / (B + 1) := by
    unfold lotClear
    rw [sum_eq_single {0} (fun S _ hS => by simp [hS]) fun h => absurd (mem_univ _) h, Fin.sum_univ_succ]
    simp only [unfound_chance]
    have h3 : ∀ i : Fin B, #(({0} : Finset (Fin (B + 1))).erase i.succ) = 1 := fun i => by
      rw [erase_eq_of_notMem (by simp [Fin.succ_ne_zero]), card_singleton]
    simp only [h3, erase_singleton, card_empty, pow_zero, pow_one, ite_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]; ring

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
  have hκ1 : (κ : ℝ) ≤ 1 := κ.2.2
  have hq : 0 ≤ (g : ℝ) * (1 - κ) := mul_nonneg hg.le (by linarith)
  have hB0 : 0 < B := Nat.pos_of_ne_zero fun h => by rw [h] at hB; simp at hB; linarith
  have hB0' : (0 : ℝ) < B := by exact_mod_cast hB0
  have hi : ∀ t, {ω : ℕ → Bool × Bool | ∀ _i : Fin B, ω ∉ blindIn t} = (blindIn t)ᶜ := fun t =>
    Set.ext fun ω => ⟨fun h => h ⟨0, hB0⟩, fun h _ => h⟩
  have h1 : {ω : ℕ → Bool × Bool | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ∀ _i : Fin B, ω ∉ blindIn s} =
      {ω | ∃ t, ω ∈ harmIn t ∧ ∀ s ≤ t, ω ∉ blindIn s} :=
    Set.ext fun ω => ⟨fun ⟨t, h2, h3⟩ => ⟨t, h2, fun s hs => h3 s hs ⟨0, hB0⟩⟩,
      fun ⟨t, h2, h3⟩ => ⟨t, h2, fun s hs _ => h3 s hs⟩⟩
  refine ⟨fun t _ => blindIn t, fun t _ => rounds_blind κ g t, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · rw [hi]; exact rounds_none_blind κ g t
  · rw [hi]; exact rounds_harm_none_blind κ g t
  · rw [h1]; exact rounds_value κ g
  · rw [h1, rounds_value]
    have hq1 : 0 < (g : ℝ) * (1 - κ) := mul_pos hg (by
      by_contra h
      have h3 : (1 : ℝ) - κ = 0 := le_antisymm (not_lt.1 h) (by linarith)
      rw [h3] at hB; simp at hB; linarith)
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hB hg]

/-- The condition of `shared_batch_breaks_bound` at figures: four test draws, a batch that finds in one round of two,
and any `g` below one. -/
theorem shared_batch_worked (g : ℝ) (hg : g < 1) : (1 / 2 : ℝ) + g * (1 - 1 / 2) < 1 / 2 * (4 : ℕ) * (1 - 1 / 2) := by
  push_cast; linarith

/-- **A lot known before the draws are fixed bounds nothing.** `lotClear` and `lotLive` take the blind draws `S` with
weights that do not depend on the lot `i`. If the adversary knows the lot and blinds only the draw that the work meets
(`S = {i}`), no test finds a blind draw, with chance one, while the work meets one, with chance one: there is no find
to set against the harm, whatever `B` and `κ` are. -/
theorem known_lot_bounds_nothing (B : ℕ) (κ : ℝ) :
    (∑ i : Fin (B + 1), 1 / ((B : ℝ) + 1) * ∑ R ∈ ({i} : Finset (Fin (B + 1))).powerset,
        κ ^ #R * (1 - κ) ^ #({i} \ R) * if R ⊆ {i} then 1 else 0) = 1 ∧
      (∑ i : Fin (B + 1), 1 / ((B : ℝ) + 1) * ∑ R ∈ ({i} : Finset (Fin (B + 1))).powerset,
        κ ^ #R * (1 - κ) ^ #({i} \ R) * if R ⊆ {i} ∧ i ∈ ({i} : Finset (Fin (B + 1))) then 1 else 0) = 1 := by
  have hB1 : (B : ℝ) + 1 ≠ 0 := by positivity
  have h1 : (∑ i : Fin (B + 1), 1 / ((B : ℝ) + 1) * ∑ R ∈ ({i} : Finset (Fin (B + 1))).powerset,
      κ ^ #R * (1 - κ) ^ #({i} \ R) * if R ⊆ {i} then 1 else 0) = 1 := by
    simp only [unfound_chance, erase_singleton, card_empty, pow_zero, mul_one, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast; field_simp
  exact ⟨h1, by simpa only [Finset.mem_singleton, and_true] using h1⟩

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
  have h1 : (anyBlind B 1 : ℝ) = 1 := by
    have : (anyBlind B 1 : ℝ) = 1 - (1 - ((1 : unitInterval) : ℝ)) ^ B := rfl
    rw [this, Set.Icc.coe_one, sub_self, zero_pow (by omega), sub_zero]
  refine ⟨fun t => ?_, fun t => ?_, le_antisymm ?_ ?_⟩
  · have := rounds_none_blind (anyBlind B 1) (g * 1) t
    rw [h1, sub_self] at this
    rwa [sub_self, zero_pow (by omega)]
  · simpa using rounds_harm (anyBlind B 1) (g * 1) t
  · have h2 := late_grading_sharp (μ := rounds (anyBlind B 1) (g * 1)) (past (Bool × Bool)) blindIn harmIn blindIn_known
      (fun t => (past (Bool × Bool)).le _ _ (harmIn_known t)) (fun _ _ => 1) 1 one_pos le_rfl
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) 1 one_pos le_rfl B hB g g.2.1 (fun t => by
        filter_upwards [rounds_none_blind (anyBlind B 1) (g * 1) t] with ω h _
        rw [h, h1, one_mul, sub_self]; exact (pow_nonneg le_rfl B)) (fun t => by
        filter_upwards [rounds_harm (anyBlind B 1) (g * 1) t] with ω h _
        rw [h, mul_one, mul_one])
    simpa [zero_pow (by omega : B ≠ 0)] using h2
  · have h3 : rounds (anyBlind B 1) (g * 1) (harmIn 0) = ENNReal.ofReal g := by
      have h4 := Measure.infinitePi_map_eval (fun _ : ℕ => (coin (anyBlind B 1)).prod (coin (g * 1))) 0
      have h5 : rounds (anyBlind B 1) (g * 1) (harmIn 0) =
          ((coin (anyBlind B 1)).prod (coin (g * 1))) {p | p.2 = true} := by
        rw [← h4, Measure.map_apply (measurable_pi_apply 0) (Set.toFinite _).measurableSet]; rfl
      rw [h5, ← ofReal_measureReal, (pair_chance _ _).2.2.1, mul_one]
    rw [← h3]
    exact measure_mono fun ω h => ⟨0, h, fun s hs => absurd hs (Nat.not_lt_zero s)⟩

/-! ### 5. The premise on harm, and the past -/

/-- **The harm must be bounded given that no draw is blind.** Three test draws a round, `x = 1/2`, `g = 1/4`: bounding
the harm of a round given only the past, by `g x = 1/8`, is not enough. If the harm falls on the rounds with no blind
draw, its chance is at least `1/8` in the first round alone, above `g / 3 = 1/12`. -/
theorem harm_given_clear_needed :
    ∃ d h : unitInterval, ∃ H : ℕ → Set (ℕ → Bool × Bool), (∀ t, MeasurableSet[past (Bool × Bool) (t + 1)] (H t)) ∧
      (∀ t, (rounds d h)⟦(blindIn t)ᶜ|past (Bool × Bool) t⟧ =ᵐ[rounds d h] fun _ => (1 - 1 / 2) ^ 3) ∧
      (∀ t, (rounds d h)⟦H t|past (Bool × Bool) t⟧ =ᵐ[rounds d h] fun _ => 1 / 4 * (1 / 2)) ∧
      ENNReal.ofReal (1 / 4 / 3) < rounds d h {ω | ∃ t, ω ∈ H t ∧ ∀ s ≤ t, ω ∉ blindIn s} := by
  have hd : (7 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨⟨7 / 8, hd⟩, 0, fun t => (blindIn t)ᶜ, fun t => (blindIn_known t).compl, fun t => ?_, fun t => ?_, ?_⟩
  · filter_upwards [rounds_none_blind ⟨7 / 8, hd⟩ 0 t] with ω h
    rw [h]; norm_num
  · filter_upwards [rounds_none_blind ⟨7 / 8, hd⟩ 0 t] with ω h
    rw [h]; norm_num
  · have h4 := Measure.infinitePi_map_eval (fun _ : ℕ => (coin ⟨7 / 8, hd⟩).prod (coin 0)) 0
    have h5 : rounds ⟨7 / 8, hd⟩ 0 (blindIn 0)ᶜ = ENNReal.ofReal (1 / 8) := by
      have : rounds ⟨7 / 8, hd⟩ 0 (blindIn 0)ᶜ = ((coin ⟨7 / 8, hd⟩).prod (coin 0)) {p | p.1 = true}ᶜ := by
        rw [← h4, Measure.map_apply (measurable_pi_apply 0) (Set.toFinite _).measurableSet]; rfl
      rw [this, ← ofReal_measureReal, (pair_chance _ _).2.1]
      norm_num
    refine lt_of_lt_of_le ?_ (measure_mono (s := (blindIn 0)ᶜ) fun ω h => ⟨0, h, fun s hs => ?_⟩)
    · rw [h5]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    · rw [Nat.le_zero.1 hs]; exact h

/-- (definition) Ten equally likely paths. -/
noncomputable def ten : Measure (Fin 10) := ENNReal.ofReal (1 / 10) • Measure.count

/-- (helper) The chance of a set of paths. -/
theorem ten_apply (A : Finset (Fin 10)) : ten (A : Set (Fin 10)) = ENNReal.ofReal (A.card / 10) := by
  rw [ten, smul_apply, Measure.count_apply_finset, smul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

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
  have hbot : ∀ A : Finset (Fin 10), ten⟦(A : Set (Fin 10))|(⊥ : MeasurableSpace (Fin 10))⟧ =
      fun _ => (A.card / 10 : ℝ) := by
    intro A
    rw [condExp_bot, integral_indicator (Set.toFinite _).measurableSet, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, ten_apply, ENNReal.toReal_ofReal (by positivity)]
  have hD : (((Finset.univ.filter fun ω : Fin 10 => ω.val < 5) : Finset (Fin 10)) : Set (Fin 10))ᶜ =
      ((Finset.univ.filter fun ω : Fin 10 => 5 ≤ ω.val : Finset (Fin 10)) : Set (Fin 10)) := by ext ω; simp
  refine ⟨fun _ => ((Finset.univ.filter fun ω : Fin 10 => ω.val < 5 : Finset (Fin 10)) : Set (Fin 10)),
    fun t => ((Finset.univ.filter fun ω : Fin 10 => ω.val = 5 + t : Finset (Fin 10)) : Set (Fin 10)),
    fun t => ?_, fun t ω => ?_, ?_⟩
  · rw [hD, hbot, show (Finset.univ.filter fun ω : Fin 10 => 5 ≤ ω.val).card = 5 by decide]
    norm_num
  · have h1 : ((Finset.univ.filter fun ω : Fin 10 => ω.val = 5 + t : Finset (Fin 10)) : Set (Fin 10)) ∩
        (((Finset.univ.filter fun ω : Fin 10 => ω.val < 5) : Finset (Fin 10)) : Set (Fin 10))ᶜ =
        ((Finset.univ.filter fun ω : Fin 10 => ω.val = 5 + t : Finset (Fin 10)) : Set (Fin 10)) := by
      ext ω; simp; omega
    have h2 : (Finset.univ.filter fun ω : Fin 10 => ω.val = 5 + t).card ≤ 1 :=
      Finset.card_le_one.2 fun a ha b hb => by
        simp only [Finset.mem_filter] at ha hb
        exact Fin.ext (by omega)
    rw [h1, hbot]
    have h3 : ((Finset.univ.filter fun ω : Fin 10 => ω.val = 5 + t).card : ℝ) ≤ 1 := by exact_mod_cast h2
    norm_num
    linarith
  · have h1 : ((Finset.univ.filter fun ω : Fin 10 => 5 ≤ ω.val : Finset (Fin 10)) : Set (Fin 10)) ⊆
        {ω | ∃ t, ω ∈ ((Finset.univ.filter fun ω : Fin 10 => ω.val = 5 + t : Finset (Fin 10)) : Set (Fin 10)) ∧
          ∀ s ≤ t, ω ∉ ((Finset.univ.filter fun ω : Fin 10 => ω.val < 5 : Finset (Fin 10)) : Set (Fin 10))} := by
      intro ω hω
      have h5 : 5 ≤ ω.val := by simpa using hω
      exact ⟨ω.val - 5, by simp; omega, fun s _ => by simp; omega⟩
    refine lt_of_lt_of_le ?_ (measure_mono h1)
    rw [ten_apply, show (Finset.univ.filter fun ω : Fin 10 => 5 ≤ ω.val).card = 5 by decide]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)

end Veil.BlindRaceControls
