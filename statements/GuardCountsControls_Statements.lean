/-
veil: release 57, controls for `Veil.GuardCounts` (Section S8.9, and four remarks). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/GuardCountsControls.lean` repeats every statement word for word.
Helper lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each
proof with `sorry`. -/
import Mathlib
import Veil.GuardCounts
import Veil.PanelMomentsControls

/-!
# Veil.GuardCountsControls: the bounds are attained, and what the premises are for

1. States: `states_sharp`: at `3 j + 2 j'` states no placement holds, at one more some does.
2. Compute outside: `needs_divisible`: for whole units the share can be certified above the capacity of part 2.
   `all_not_one`: a bound on the share of all refused work bounds no one party's share. `needs_largest_demand`: part 3
   fails if `C / w` is at most some party's demand but not that of a party with the largest charge.
3. Terms: `needs_one_meter`: with a meter each, two decisions exceed the chain's reservation.
4. Standbys: `standby_count_met`: the premises under which the count is exact can be met.
5. Makers: `makers_met`: the premises can be met with the bound attained. `needs_apart`: the bound fails if one cause
   breaks two makers' parts together, though each maker alone keeps its rate.
6. Remarks: `silent_attained`: the two-point bound is attained. `one_check_fixes_nothing`, `needs_refusal`: one check,
or a check that never refuses, leaves the common part open. `one_plant_cannot_tell`: one plant a batch cannot tell blind
batches from hard items. `needs_missed_share`: Proposition 13.2 fails if `r` is the share that the channel finds of all
the evidence, and not of what the checks have missed. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal
open Veil.GuardCounts

namespace Veil.GuardCountsControls

/-- **The count of states is sharp.** With `3 j + 2 j'` states no number of seats, placement, and quorum holds against
`j` compelled states and `j'` cut off; with one state more some do. -/
theorem states_sharp (j j' : ℕ) :
    ¬ Withstands (3 * j + 2 * j') j j' ∧ Withstands (3 * j + 2 * j' + 1) j j' := by
  sorry

/-- **Part 2 needs work to be divisible.** Three whole units are refused, each needs one operation, and `1.9` can be
done outside. At most one whole unit runs outside, a third of the refused work, so a share of `1/2` is certified,
although `C = 1.9` is more than `ℓ w r = 1.5`. -/
theorem needs_divisible :
    (∀ n : ℕ, n ≤ 3 → (1 : ℝ) * n ≤ 19 / 10 → (n : ℝ) / 3 ≤ 1 / 2) ∧ ¬ (19 / 10 : ℝ) ≤ 1 / 2 * 1 * 3 := by
  sorry

/-- **A bound on the share of all refused work bounds no one party's share (part 2).** Two parties had one unit and nine
refused, and one unit's work can be done outside. At most a tenth of all of it runs outside, and all of the first
party's can. -/
theorem all_not_one :
    (∀ n ops : Fin 2 → ℝ, Outside ![1, 9] 1 1 n ops → (∑ p, n p) / ∑ p, (![1, 9] : Fin 2 → ℝ) p ≤ 1 / 10) ∧
      ∃ n ops : Fin 2 → ℝ, Outside ![1, 9] 1 1 n ops ∧ n 0 / (![1, 9] : Fin 2 → ℝ) 0 = 1 := by
  sorry

/-- **Part 3 needs the demand of a party with the largest charge.** The adversary's party, with the largest charge
`γ + u = 2`, had one unit refused, another party, uncharged, ten; five units can run outside. The capacity is less than
the second party's demand. Refusing everything is certified to stay below a charge of `3`, although
`(γ + max u) C / w = 10`. -/
theorem needs_largest_demand :
    (∀ n ops : Fin 2 → ℝ, Outside ![1, 10] 1 5 n ops → outsideCharge 1 ![1, 0] {0} n < 3) ∧
      (5 : ℝ) / 1 ≤ (![1, 10] : Fin 2 → ℝ) 1 ∧ (∀ p, (![1, 0] : Fin 2 → ℝ) p ≤ (![1, 0] : Fin 2 → ℝ) 0) ∧
      ¬ (1 + (![1, 0] : Fin 2 → ℝ) 0) * (5 / 1) < 3 := by
  sorry

/-- **Part 1 needs one meter.** With a meter for each decision, a decision and its renewal, whose terms end at `1` and
`2` after the margin `B > 0` is added to each, can let through more than the chain's reservation. -/
theorem needs_one_meter (B e : ℝ) (hB : 0 < B) (he : 0 < e) :
    ∃ (S E : ℕ → ℝ) (use : ℕ → Measure ℝ), (∀ i, use i (Set.Icc (S i) (E i + B))ᶜ = 0) ∧
      (∀ i s t, s ≤ t → use i (Set.Icc s t) ≤ ENNReal.ofReal (e * (t - s))) ∧
      ENNReal.ofReal (e * (E 1 + B - S 0)) < ∑ i ∈ range 2, use i Set.univ := by
  sorry

/-- **The premises of the exact count can be met.** For `A` marked standbys, none seated at the start, and pools of
`e_min ≥ A > 0` members, some process of appointments brings a marked standby with chance exactly `(A − M) / e_min`. -/
theorem standby_count_met (A emin : ℕ) (hA : 0 < A) (he : A ≤ emin) :
    ∃ P : Veil.Process Bool, ∀ h : List Bool, (∑ x : Bool, if id x then P.law h.reverse x else 0) =
      ((A - (0 + Veil.Panels4.markedHeld id (fun g => range g.length) h) : ℕ) : ℝ) / emin := by
  sorry

/-! ### Makers -/

/-- (definition) What has happened before round `t`, in the model below: nothing before round `0`, everything after. -/
@[instance_reducible] def soFar (t : ℕ) : MeasurableSpace (ℕ → Bool) :=
  if t = 0 then ⊥ else MeasurableSpace.pi

/-- (definition) The model's breaks: in round `0` every maker breaks if the one coin says so, and later none does. One
coin is one cause. -/
def oneCause (n : ℕ) (t : ℕ) (_ : Fin n) : Set (ℕ → Bool) := if t = 0 then {ω | ω 0 = true} else ∅

/-- (helper) The model's coin. -/
theorem coin_event : MeasurableSet {ω : ℕ → Bool | ω 0 = true} := by
  sorry

/-- (helper) The model's facts: what is known grows, breaks are known after their round, and any set of makers breaks in
a round with chance at most the coin's. -/
theorem oneCause_facts (n : ℕ) (s : unitInterval) :
    (∀ t, soFar t ≤ MeasurableSpace.pi) ∧ Monotone soFar ∧ (∀ t i, MeasurableSet[soFar (t + 1)] (oneCause n t i)) ∧
      ∀ t (S : Finset (Fin n)), S.Nonempty →
        ∀ᵐ ω ∂LedgerSpace.coins s, ((LedgerSpace.coins s)⟦⋂ i ∈ S, oneCause n t i|soFar t⟧) ω ≤ s := by
  sorry

/-- (helper) In the first round all makers' parts are broken exactly if the coin says so. -/
theorem oneCause_down (n : ℕ) (hn : 0 < n) (s : unitInterval) :
    (LedgerSpace.coins s).real {ω | ∃ t < 1, ∀ i, ω ∈ brokenIn (oneCause n) (fun _ => 1) t i} = s := by
  sorry

/-- **The premises of `Veil.GuardCounts.makers_all_down` can be met, and the bound attained.** One maker, whose parts
break in the first round with chance `s`: all makers' parts are broken in that round with chance exactly the bound. -/
theorem makers_met (s : unitInterval) :
    (∀ t (S : Finset (Fin 1)), ∀ᵐ ω ∂LedgerSpace.coins s,
        ((LedgerSpace.coins s)⟦⋂ i ∈ S, oneCause 1 t i|soFar t⟧) ω ≤ ∏ _i ∈ S, (s : ℝ)) ∧
      (LedgerSpace.coins s).real {ω | ∃ t < 1, ∀ i, ω ∈ brokenIn (oneCause 1) (fun _ => 1) t i} =
        ∑ i : Fin 1, (1 : ℕ) * (s : ℝ) * ∏ _k ∈ univ.erase i, (1 - (1 - (s : ℝ)) ^ 1) := by
  sorry

/-- **One cause that breaks two makers' parts.** Two makers' parts break together, by one coin of chance `1/4`. What is
known grows with the rounds, and given it each maker alone breaks with chance at most `1/4` in any round; but both are
broken in the first round with chance `1/4`, and the bound for two makers is `1/8`. -/
theorem needs_apart : ∃ s : unitInterval, (s : ℝ) = 1 / 4 ∧
    (∀ t (i : Fin 2), ∀ᵐ ω ∂LedgerSpace.coins s, ((LedgerSpace.coins s)⟦oneCause 2 t i|soFar t⟧) ω ≤ s) ∧
      ∑ i : Fin 2, (1 : ℕ) * (s : ℝ) * ∏ _k ∈ univ.erase i, (1 - (1 - (s : ℝ)) ^ 1) <
        (LedgerSpace.coins s).real {ω | ∃ t < 1, ∀ i, ω ∈ brokenIn (oneCause 2) (fun _ => 1) t i} := by
  sorry

/-! ### The remarks -/

/-- **The two-point bound is attained.** Two laws that share no record, at total variation one: a rule that never
certifies the false premise certifies the true one with chance one, `α + tv`. -/
theorem silent_attained :
    tvDist (Measure.dirac true) (Measure.dirac false) / 2 = 1 ∧ (Measure.dirac false).real {true} = 0 ∧
      (Measure.dirac true).real {true} = 0 + tvDist (Measure.dirac true) (Measure.dirac false) / 2 := by
  sorry

/-- **One check fixes nothing (`Veil.GuardCounts.common_part_unique` at `k = 1`).** No blind rounds and a check that
passes one attempt in two, or a quarter of the rounds blind and one in three elsewhere: the same rate, which is also the
joint rate. -/
theorem one_check_fixes_nothing :
    (0 : ℝ) + (1 - 0) * (1 / 2) = 1 / 4 + (1 - 1 / 4) * (1 / 3) ∧ (0 : ℝ) ≠ 1 / 4 := by
  sorry

/-- **Each check must refuse something elsewhere.** Two checks, the second of which passes everything: with no blind
rounds and with a quarter of the rounds blind, both checks have the same rates and the same joint rate. -/
theorem needs_refusal (r r' : ℕ → ℝ) (h0 : r 0 = 1 / 2) (h1 : r 1 = 1) (h0' : r' 0 = 1 / 3) (h1' : r' 1 = 1) :
    (∀ i < 2, (0 : ℝ) + (1 - 0) * r i = 1 / 4 + (1 - 1 / 4) * r' i) ∧
      (0 : ℝ) + (1 - 0) * ∏ i ∈ range 2, r i = 1 / 4 + (1 - 1 / 4) * ∏ i ∈ range 2, r' i := by
  sorry

/-- **One plant a batch cannot tell blind batches from hard items.** A quarter of the batches blind and no plant passed
elsewhere, or no blind batch and every plant passed everywhere with chance `1/4`: one plant passes everywhere with the
same chance `1/4`. Two plants of the class tell them apart: both pass with chance `1/4` and `1/16`. -/
theorem one_plant_cannot_tell :
    (1 / 4 : ℝ) + (1 - 1 / 4) * 0 = 0 + (1 - 0) * (1 / 4) ∧
      (1 / 4 : ℝ) + (1 - 1 / 4) * 0 ^ 2 ≠ 0 + (1 - 0) * (1 / 4) ^ 2 := by
  sorry

/-- **Proposition 13.2 needs the share of what the checks have not found.** A channel that surfaces half of all the
evidence, but just the half that the checks surface too, adds nothing: the chance stays `1/2`, and not `3/4`. -/
theorem needs_missed_share : ∃ (s : unitInterval) (C H : Set (ℕ → Bool)), MeasurableSet C ∧ MeasurableSet H ∧
    (LedgerSpace.coins s).real C = 1 / 2 ∧ (LedgerSpace.coins s).real H = 1 / 2 ∧
      (LedgerSpace.coins s).real (C ∪ H) = 1 / 2 ∧ (1 : ℝ) - (1 - 1 / 2) * (1 - 1 / 2) = 3 / 4 := by
  sorry

end Veil.GuardCountsControls
