/-
veil: release 55, standby seats and the newcomers' room (Proposition 12.15(3)). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/StandbySeats.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Panels3

/-!
# Veil.StandbySeats: standby seats and the newcomers' room

Proposition 12.15(3) of version 5. Version 4 activates a standby while each unit it belongs to is below its cap, which
does not check the room that the newcomers hold together.

1. `caps_always`, `standby_seats`: with the newcomers counted as one more unit, whose cap is the room, every sequence of
   activations, departures, and passed entries keeps the caps, and a coalition whose established names lie in at most
   `m k` chosen units under some count `k` holds at most `∑ m k · cap k + room` active seats. `admits_of_all`: a rule that
   asks more implies this one.
2. `version4_rule_counterexample`: under version 4's rule, 32 seats become 34, the harmful level, with every unit cap
   kept. `version4_rule_no_bound`: that rule lets in any number of newcomers. `entry_needs_room`: a newcomer that passes
   entry must fit its units' caps. `return_needs_rule`: so must a rebuilt seat that returns.
-/

open scoped BigOperators

namespace Veil.StandbySeats

/-! ### Standby seats and the newcomers' room -/

section Seats

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β] {n : ℕ}

/-- The seats that the established names of unit `j` hold under count `k`, among the active names `S`. The names in
`new` are newcomers and are not counted here. -/
def unitSeats (u : Fin n → ι → β) (h : ι → ℕ) (new S : Finset ι) (k : Fin n) (j : β) : ℕ :=
  ∑ i ∈ S.filter (fun i => i ∉ new ∧ u k i = j), h i

/-- The seats that the newcomers hold together, among the active names `S`. -/
def newSeats (h : ι → ℕ) (new S : Finset ι) : ℕ := ∑ i ∈ S.filter (fun i => i ∈ new), h i

/-- The active names `S` are within the caps: under every count `k` the established names of each unit hold at most
`cap k` seats, and the newcomers together hold at most `room`. -/
def WithinCaps (u : Fin n → ι → β) (h : ι → ℕ) (cap : Fin n → ℕ) (room : ℕ) (new S : Finset ι) : Prop :=
  (∀ k j, unitSeats u h new S k j ≤ cap k) ∧ newSeats h new S ≤ room

/-- The corrected rule. A standby `b` may be activated only while each unit it belongs to is below its cap, the
newcomers together counted as one unit whose cap is the room. (What the proof needs is stated: an established standby
needs its units below their caps, a newcomer needs the room. A rule that asks more, as when a newcomer's own units
must be below their caps too, or when a unit's count includes its newcomers, implies this one: `admits_of_all`.) -/
def Admits (u : Fin n → ι → β) (h : ι → ℕ) (cap : Fin n → ℕ) (room : ℕ) (new S : Finset ι) (b : ι) : Prop :=
  (b ∉ new → ∀ k, unitSeats u h new S k (u k b) < cap k) ∧ (b ∈ new → newSeats h new S < room)

/-- One event of the registry, on the pair (active names, newcomers). A departure removes any names. An activation
seats one standby, which holds one seat, under the corrected rule. A newcomer that passes entry counts from then on
under its own units, and does so only if its seats fit their caps. -/
inductive Step (u : Fin n → ι → β) (h : ι → ℕ) (cap : Fin n → ℕ) (room : ℕ) :
    Finset ι × Finset ι → Finset ι × Finset ι → Prop
  | depart (S S' new : Finset ι) : S' ⊆ S → Step u h cap room (S, new) (S', new)
  | activate (S new : Finset ι) (b : ι) : b ∉ S → h b = 1 → Admits u h cap room new S b →
      Step u h cap room (S, new) (insert b S, new)
  | passEntry (S new : Finset ι) (b : ι) : b ∈ new →
      (b ∈ S → ∀ k, unitSeats u h new S k (u k b) + h b ≤ cap k) → Step u h cap room (S, new) (S, new.erase b)

/-- (helper) A rule that counts every active name of a unit, its newcomers included, implies the corrected rule. -/
theorem admits_of_all (u : Fin n → ι → β) (h : ι → ℕ) (cap : Fin n → ℕ) (room : ℕ) (new S : Finset ι) (b : ι)
    (hall : ∀ k, ∑ i ∈ S.filter (fun i => u k i = u k b), h i < cap k)
    (hnew : b ∈ new → newSeats h new S < room) : Admits u h cap room new S b := by
  sorry

/-- **Proposition 12.15(3), one event.** A departure, an activation under the corrected rule, and a passed entry whose
seats fit each keep the caps. -/
theorem step_within (u : Fin n → ι → β) (h : ι → ℕ) (cap : Fin n → ℕ) (room : ℕ) (s s' : Finset ι × Finset ι)
    (hs : Step u h cap room s s') (hw : WithinCaps u h cap room s.2 s.1) : WithinCaps u h cap room s'.2 s'.1 := by
  sorry

/-- **Proposition 12.15(3), every sequence of events.** From a state within the caps, activations under the corrected
rule, departures, and passed entries, in any order and number, leave a state within the caps. -/
theorem caps_always (u : Fin n → ι → β) (h : ι → ℕ) (cap : Fin n → ℕ) (room : ℕ) (s₀ s : Finset ι × Finset ι)
    (hs : Relation.ReflTransGen (Step u h cap room) s₀ s) (h0 : WithinCaps u h cap room s₀.2 s₀.1) :
    WithinCaps u h cap room s.2 s.1 := by
  sorry

/-- **Proposition 12.15(3), corrected.** Start within the caps and make any sequence of activations under the corrected
rule, departures, and passed entries. A coalition `C` of active names, each of whose established names lies under some
count `k` in one of at most `m k` chosen units `A k`, then holds at most `∑ m k · cap k + room` seats. -/
theorem standby_seats [Fintype ι] (u : Fin n → ι → β) (h : ι → ℕ) (cap : Fin n → ℕ) (room : ℕ)
    (S₀ new₀ S new : Finset ι) (hs : Relation.ReflTransGen (Step u h cap room) (S₀, new₀) (S, new))
    (h0 : WithinCaps u h cap room new₀ S₀) (C : Finset ι) (hCS : C ⊆ S) (A : Fin n → Finset β) (m : Fin n → ℕ)
    (hA : ∀ k, (A k).card ≤ m k) (hC : ∀ i ∈ C, i ∉ new → ∃ k, u k i ∈ A k) :
    ∑ i ∈ C, h i ≤ ∑ k, m k * cap k + room := by
  sorry

end Seats

/-- (helper) The example's units under one count, the controlling party. Names `0` to `29` lie in six units of five;
every other name is alone in its unit. -/
def exUnit : Fin 1 → Fin 102 → Fin 102 := fun _ i =>
  if i.val < 30 then ⟨i.val / 5, lt_of_le_of_lt (Nat.div_le_self _ _) i.isLt⟩ else i

/-- (helper) The example's newcomers: `30` and `31` hold the two seats of the room, `100` and `101` are standbys. -/
def exNew : Finset (Fin 102) := {30, 31, 100, 101}

/-- (helper) The example's seats before anything happens: names `0` to `99` hold one each. -/
def exS0 : Finset (Fin 102) := Finset.univ.filter fun i => i.val < 100

/-- (helper) Two honest seats, `98` and `99`, fall silent. -/
def exS1 : Finset (Fin 102) := Finset.univ.filter fun i => i.val < 98

/-- (helper) The coalition: the six units, the two seated newcomers, and the two newcomer standbys. -/
def exC : Finset (Fin 102) := Finset.univ.filter fun i => i.val < 32 ∨ 100 ≤ i.val

set_option maxRecDepth 100000 in
/-- **Version 4's rule lets the coalition pass its bound.** There are `100` seats under one count with cap `5`, a room
of `2`, and a quorum of `67`. The start is within the caps, and the coalition holds `32 = 6·5 + 2` seats. Two honest
seats fall silent, and two newcomer standbys, each alone in its unit, are seated in turn. Each activation meets
version 4's rule (its unit, empty until then, is below its cap), so every unit's cap, newcomers counted, still holds.
The coalition then holds `34` seats, the harmful level `100 − 67 + 1`, and the newcomers hold `4`. The corrected rule
refuses both standbys. -/
theorem version4_rule_counterexample :
    WithinCaps exUnit (fun _ => 1) (fun _ => 5) 2 exNew exS0 ∧
      Panels3.CapsHold exUnit (fun _ => 1) (fun _ => 5) exS0 ∧ (exC ∩ exS0).card = 6 * 5 + 2 ∧
      exS0.card = 100 ∧ exS1 ⊆ exS0 ∧ (exS0 \ exS1).card = 2 ∧ Disjoint (exS0 \ exS1) exC ∧
      (∀ k, ∑ _i ∈ exS1.filter (fun i => exUnit k i = exUnit k 100), 1 + 1 ≤ 5) ∧
      (∀ k, ∑ _i ∈ (insert 100 exS1).filter (fun i => exUnit k i = exUnit k 101), 1 + 1 ≤ 5) ∧
      Panels3.CapsHold exUnit (fun _ => 1) (fun _ => 5) (insert 101 (insert 100 exS1)) ∧
      (exC ∩ insert 101 (insert 100 exS1)).card = 34 ∧ 100 - 67 + 1 = 34 ∧
      newSeats (fun _ => 1) exNew (insert 101 (insert 100 exS1)) = 4 ∧
      ¬ Admits exUnit (fun _ => 1) (fun _ => 5) 2 exNew exS1 100 ∧
      ¬ Admits exUnit (fun _ => 1) (fun _ => 5) 2 exNew exS1 101 := by
  sorry

/-- **Version 4's rule sets no bound on newcomers.** Let every name be a newcomer alone in its unit under every count,
with every cap at least `1`. From no active seat, version 4's rule admits name `t` when names `0` to `t − 1` are seated,
for every `t`; every unit cap holds, and the newcomers hold `t` seats. Only the limit on standbys seated at once stops
it. -/
theorem version4_rule_no_bound {n : ℕ} (cap : Fin n → ℕ) (hcap : ∀ k, 1 ≤ cap k) (t : ℕ) :
    Panels3.CapsHold (fun _ i => i) (fun _ => 1) cap (Finset.range t) ∧
      (∀ k, ∑ _i ∈ (Finset.range t).filter (fun i => i = t), 1 + 1 ≤ cap k) ∧
      newSeats (fun _ => 1) (Finset.range t) (Finset.range t) = t := by
  sorry

/-- **Passing entry must check the units.** One count, one unit with cap `1`, room `1`. An established name `0` and a
newcomer `1` of the same unit hold one seat each, within the caps. If the newcomer passes entry with no check, the unit
holds `2` seats, and the freed room seats newcomer `2` of the unit under the corrected rule for activations: the
unit's three names hold `3` seats, past `1·1 + 1 = 2`. -/
theorem entry_needs_room :
    let u : Fin 1 → Fin 3 → Fin 1 := fun _ _ => 0
    WithinCaps u (fun _ => 1) (fun _ => 1) 1 {1, 2} {0, 1} ∧
      ¬ WithinCaps u (fun _ => 1) (fun _ => 1) 1 {2} {0, 1} ∧
      Admits u (fun _ => 1) (fun _ => 1) 1 {2} {0, 1} 2 ∧
      1 * 1 + 1 < (insert (2 : Fin 3) ({0, 1} : Finset (Fin 3))).card := by
  sorry

/-- **A rebuilt seat must return under the same rule.** One count, cap `1`, no newcomers, no room. Names `0` and `2`
lie in unit `0`, names `1` and `3` in units `1` and `2`. Seats `0` and `1` fall silent; standbys `2` and `3` are
admitted in turn under the corrected rule. If seat `0` is rebuilt and returns in place of standby `3` with no check,
unit `0` holds `2` seats, above its cap; the corrected rule refuses the return while standby `2` sits. -/
theorem return_needs_rule :
    let u : Fin 1 → Fin 4 → Fin 3 := fun _ => ![0, 1, 0, 2]
    WithinCaps u (fun _ => 1) (fun _ => 1) 0 ∅ {0, 1} ∧
      Admits u (fun _ => 1) (fun _ => 1) 0 ∅ ∅ 2 ∧ Admits u (fun _ => 1) (fun _ => 1) 0 ∅ {2} 3 ∧
      ¬ WithinCaps u (fun _ => 1) (fun _ => 1) 0 ∅ {0, 2} ∧ ¬ Admits u (fun _ => 1) (fun _ => 1) 0 ∅ {2} 0 := by
  sorry

end Veil.StandbySeats
