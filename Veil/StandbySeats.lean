/-
veil: release 55, standby seats and the newcomers' room (Proposition 12.15(3)). PROOFS, 22 December 2026.
The statements are those of statements/StandbySeats_Statements.lean, word for word. Helper lemmas carry docstrings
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
  refine ⟨fun _ k => lt_of_le_of_lt ?_ (hall k), hnew⟩
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.2⟩

/-- **Proposition 12.15(3), one event.** A departure, an activation under the corrected rule, and a passed entry whose
seats fit each keep the caps. -/
theorem step_within (u : Fin n → ι → β) (h : ι → ℕ) (cap : Fin n → ℕ) (room : ℕ) (s s' : Finset ι × Finset ι)
    (hs : Step u h cap room s s') (hw : WithinCaps u h cap room s.2 s.1) : WithinCaps u h cap room s'.2 s'.1 := by
  obtain ⟨h1, h2⟩ := hw
  cases hs with
  | depart S S' new hsub =>
    exact ⟨fun k j => (Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hsub)).trans (h1 k j),
      (Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hsub)).trans h2⟩
  | activate S new b hb hone hadm =>
    change WithinCaps u h cap room new (insert b S)
    refine ⟨fun k j => ?_, ?_⟩
    · unfold unitSeats
      rw [Finset.filter_insert]
      split_ifs with hj
      · rw [Finset.sum_insert (fun hm => hb (Finset.mem_filter.1 hm).1), hone]
        have := hadm.1 hj.1 k
        unfold unitSeats at this
        rw [hj.2] at this
        omega
      · exact h1 k j
    · unfold newSeats
      rw [Finset.filter_insert]
      split_ifs with hj
      · rw [Finset.sum_insert (fun hm => hb (Finset.mem_filter.1 hm).1), hone]
        have := hadm.2 hj
        unfold newSeats at this
        omega
      · exact h2
  | passEntry S new b hb hfit =>
    refine ⟨fun k j => ?_, ?_⟩
    · unfold unitSeats
      by_cases hin : b ∈ S ∧ u k b = j
      · have hf : S.filter (fun i => i ∉ new.erase b ∧ u k i = j) =
            insert b (S.filter (fun i => i ∉ new ∧ u k i = j)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨hi, hn, hj⟩
            by_cases hib : i = b
            · exact Or.inl hib
            · exact Or.inr ⟨hi, hn hib, hj⟩
          · rintro (rfl | ⟨hi, hn, hj⟩)
            · exact ⟨hin.1, fun hne => absurd rfl hne, hin.2⟩
            · exact ⟨hi, fun _ => hn, hj⟩
        rw [hf, Finset.sum_insert (by simp [hb])]
        have := hfit hin.1 k
        unfold unitSeats at this
        rw [hin.2] at this
        omega
      · refine le_trans (Finset.sum_le_sum_of_subset ?_) (h1 k j)
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_erase, not_and] at hi ⊢
        obtain ⟨hiS, hn, hj⟩ := hi
        refine ⟨hiS, hn ?_, hj⟩
        rintro rfl
        exact hin ⟨hiS, hj⟩
    · refine le_trans (Finset.sum_le_sum_of_subset ?_) h2
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_erase] at hi ⊢
      exact ⟨hi.1, hi.2.2⟩

/-- **Proposition 12.15(3), every sequence of events.** From a state within the caps, activations under the corrected
rule, departures, and passed entries, in any order and number, leave a state within the caps. -/
theorem caps_always (u : Fin n → ι → β) (h : ι → ℕ) (cap : Fin n → ℕ) (room : ℕ) (s₀ s : Finset ι × Finset ι)
    (hs : Relation.ReflTransGen (Step u h cap room) s₀ s) (h0 : WithinCaps u h cap room s₀.2 s₀.1) :
    WithinCaps u h cap room s.2 s.1 := by
  induction hs with
  | refl => exact h0
  | tail _ hstep ih => exact step_within u h cap room _ _ hstep ih

/-- **Proposition 12.15(3), corrected.** Start within the caps and make any sequence of activations under the corrected
rule, departures, and passed entries. A coalition `C` of active names, each of whose established names lies under some
count `k` in one of at most `m k` chosen units `A k`, then holds at most `∑ m k · cap k + room` seats. -/
theorem standby_seats [Fintype ι] (u : Fin n → ι → β) (h : ι → ℕ) (cap : Fin n → ℕ) (room : ℕ)
    (S₀ new₀ S new : Finset ι) (hs : Relation.ReflTransGen (Step u h cap room) (S₀, new₀) (S, new))
    (h0 : WithinCaps u h cap room new₀ S₀) (C : Finset ι) (hCS : C ⊆ S) (A : Fin n → Finset β) (m : Fin n → ℕ)
    (hA : ∀ k, (A k).card ≤ m k) (hC : ∀ i ∈ C, i ∉ new → ∃ k, u k i ∈ A k) :
    ∑ i ∈ C, h i ≤ ∑ k, m k * cap k + room := by
  obtain ⟨h1, h2⟩ := caps_always u h cap room _ _ hs h0
  have := Veil.seats_le u (fun i => if i ∈ S then h i else 0) new cap room
    (fun k j => by
      rw [← Finset.sum_filter]
      refine le_of_eq_of_le ?_ (h1 k j)
      unfold unitSeats
      congr 1
      ext i; simp [and_comm])
    (by
      rw [← Finset.sum_filter]
      refine le_of_eq_of_le ?_ h2
      unfold newSeats
      congr 1
      ext i; simp [and_comm])
    C A m hA hC
  refine le_of_eq_of_le ?_ this
  exact Finset.sum_congr rfl fun i hi => by simp [hCS hi]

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
  have a1 : ∀ k, ∑ _i ∈ exS1.filter (fun i => exUnit k i = exUnit k 100), 1 + 1 ≤ 5 := by decide +kernel
  have a2 : ∀ k, ∑ _i ∈ (insert 100 exS1).filter (fun i => exUnit k i = exUnit k 101), 1 + 1 ≤ 5 := by
    decide +kernel
  have c0 : Panels3.CapsHold exUnit (fun _ => 1) (fun _ => 5) exS0 := by
    unfold Panels3.CapsHold; decide +kernel
  have hsub : exS1 ⊆ exS0 := by decide +kernel
  have c1 : Panels3.CapsHold exUnit (fun _ => 1) (fun _ => 5) exS1 := fun k j =>
    (Finset.sum_le_sum_of_subset (Finset.filter_subset_filter _ hsub)).trans (c0 k j)
  have c2 := Panels3.activate_keeps_caps exUnit (fun _ => 1) (fun _ => 5) exS1 100 c1 (by decide +kernel) a1
  have c3 := Panels3.activate_keeps_caps exUnit (fun _ => 1) (fun _ => 5) (insert 100 exS1) 101 c2
    (by decide +kernel) a2
  have hn1 : newSeats (fun _ => 1) exNew exS1 = 2 := by decide +kernel
  refine ⟨⟨fun k j => ?_, by decide +kernel⟩, c0, by decide +kernel, by decide +kernel, hsub, by decide +kernel,
    by decide +kernel, a1, a2, c3, by decide +kernel, by norm_num, by decide +kernel, fun h => ?_, fun h => ?_⟩
  · refine le_trans (Finset.sum_le_sum_of_subset ?_) (c0 k j)
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.2⟩
  · have := h.2 (by decide +kernel); omega
  · have := h.2 (by decide +kernel); omega

/-- **Version 4's rule sets no bound on newcomers.** Let every name be a newcomer alone in its unit under every count,
with every cap at least `1`. From no active seat, version 4's rule admits name `t` when names `0` to `t − 1` are seated,
for every `t`; every unit cap holds, and the newcomers hold `t` seats. Only the limit on standbys seated at once stops
it. -/
theorem version4_rule_no_bound {n : ℕ} (cap : Fin n → ℕ) (hcap : ∀ k, 1 ≤ cap k) (t : ℕ) :
    Panels3.CapsHold (fun _ i => i) (fun _ => 1) cap (Finset.range t) ∧
      (∀ k, ∑ _i ∈ (Finset.range t).filter (fun i => i = t), 1 + 1 ≤ cap k) ∧
      newSeats (fun _ => 1) (Finset.range t) (Finset.range t) = t := by
  refine ⟨fun k j => ?_, fun k => ?_, ?_⟩
  · refine le_trans ?_ (hcap k)
    rw [Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter] at ha hb; exact ha.2.trans hb.2.symm
  · have : (Finset.range t).filter (fun i => i = t) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun i hi => (Finset.mem_range.1 hi).ne
    rw [this]; simpa using hcap k
  · unfold newSeats
    rw [Finset.filter_true_of_mem fun i hi => hi]; simp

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
  unfold WithinCaps Admits unitSeats newSeats
  decide

/-- **A rebuilt seat must return under the same rule.** One count, cap `1`, no newcomers, no room. Names `0` and `2`
lie in unit `0`, names `1` and `3` in units `1` and `2`. Seats `0` and `1` fall silent; standbys `2` and `3` are
admitted in turn under the corrected rule. If seat `0` is rebuilt and returns in place of standby `3` with no check,
unit `0` holds `2` seats, above its cap; the corrected rule refuses the return while standby `2` sits. -/
theorem return_needs_rule :
    let u : Fin 1 → Fin 4 → Fin 3 := fun _ => ![0, 1, 0, 2]
    WithinCaps u (fun _ => 1) (fun _ => 1) 0 ∅ {0, 1} ∧
      Admits u (fun _ => 1) (fun _ => 1) 0 ∅ ∅ 2 ∧ Admits u (fun _ => 1) (fun _ => 1) 0 ∅ {2} 3 ∧
      ¬ WithinCaps u (fun _ => 1) (fun _ => 1) 0 ∅ {0, 2} ∧ ¬ Admits u (fun _ => 1) (fun _ => 1) 0 ∅ {2} 0 := by
  unfold WithinCaps Admits unitSeats newSeats
  decide

end Veil.StandbySeats
