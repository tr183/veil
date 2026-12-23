/-
veil: release 57, numbers that follow from the threats, and from public counts (Section S8.9), and four remarks of
Sections 7, 11, and 13. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/GuardCounts.lean` repeats every statement word for word. Helper lemmas
carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. -/
import Mathlib
import Veil.PanelMoments
import Veil.Bottleneck
import Veil.Review7

/-!
# Veil.GuardCounts: states and units, outside compute, intervals, standbys, makers, and four remarks

Section S8.9, "Numbers that follow from the threats, and from public counts".
1. **States and units.** `states_iff`: some placement of seats on `J` states and some quorum hold against `j` compelled
   states while `j'` others are cut off exactly when `J ≥ 3 j + 2 j' + 1`; `states_most`; `reach_iff`: if every seat
   answers to `d` states, against one compelled state exactly when `J ≥ 3 d + 1`; `units_floor`: more than `3 (m + x) /
   κ` units; `worked_states`, `worked_units`, `worked_compromise`. Safe and live are stated of sets of approving seats
   (`SafeFor`, `LiveFor`), and the counts of Propositions 12.6 and 12.11 are derived.
2. **Compute outside.** `outside_le`, `outside_attained` (part 1), `capacity_share_iff`, `capacity_party_iff` (part 2),
   `refuse_safer_iff` (part 3), `worked_compute`. Units of work are amounts: work is divisible.
3. **Terms and intervals.** `chain_one_meter`, `chain_charge`, `chain_each_meter` (part 1), `rounds_charged_iff` (part
   2), `interval_iff` (part 3), `worked_interval`, `worked_devices`.
4. **The pool of standbys.** `standby_count_le`, `standby_count_attained`, `count_le_union` (part 1), `standby_floor`
   (part 2), and the figures, over the appointments of `Veil.Panels4` and `Veil.Review7`.
5. **Parts from several makers.** `windows_le`, `makers_all_down` (a grid of rounds), `makers_at_once` (continuous time,
   by refining grids), `worked_makers`. The premise is the text's rate in this form: given everything that has happened
   before time `a`, all makers of any set `S` have a break from `a` on and before `b` with chance at most
   `∏_{i ∈ S} (1 − exp (−λ_i (b − a)))`. That breaks at rates of at most `λ_i` satisfy it, as thinnings of independent
   Poisson processes, is the text's step and is not proved here.

And four remarks.
6. `silent_failure_two_point`, `clean_record_product`, `worked_attempts` (Section S9.11, failures that show nothing);
   `common_part_unique`, `worked_common_part` (the form `s + (1 − s) ρ^k` of Section 7, read on study 5);
   `blind_le_two_plants`, `two_plants_fix_blind` (two plants of one class in a batch); `combined_rate_cond`,
   `combined_rate_past` (Proposition 13.2 without independence).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal

namespace Veil.GuardCounts

/-! ### 1. States and units -/

section States

/-- (definition) A quorum `Q` is safe when the seats in `cap` are captured: any two sets of at least `Q` seats share a
seat that is not captured, so that no two conflicting entries can pass. -/
def SafeFor {N : ℕ} (Q : ℕ) (cap : Finset (Fin N)) : Prop :=
  ∀ A B : Finset (Fin N), Q ≤ #A → Q ≤ #B → ∃ i ∈ A ∩ B, i ∉ cap

/-- (definition) A quorum `Q` is live when the seats in `out` approve nothing: at least `Q` seats are left. -/
def LiveFor {N : ℕ} (Q : ℕ) (out : Finset (Fin N)) : Prop := Q ≤ #outᶜ

/-- (helper) Safety as a count (Proposition 12.6(1)). -/
theorem safe_iff {N : ℕ} (Q : ℕ) (hQ : Q ≤ N) (cap : Finset (Fin N)) : SafeFor Q cap ↔ N + #cap < 2 * Q := by
  sorry

/-- (helper) Liveness as a count (Proposition 12.11(1)). -/
theorem live_iff {N : ℕ} (Q : ℕ) (out : Finset (Fin N)) : LiveFor Q out ↔ Q + #out ≤ N := by
  sorry

/-- (definition) The seats of a set of states. -/
def seatsIn {N J : ℕ} (st : Fin N → Fin J) (S : Finset (Fin J)) : Finset (Fin N) := univ.filter fun i => st i ∈ S

/-- (helper) The seats of a set of states number the sum over its states. -/
theorem seatsIn_card {N J : ℕ} (st : Fin N → Fin J) (S : Finset (Fin J)) :
    #(seatsIn st S) = ∑ c ∈ S, #(seatsIn st {c}) := by
  sorry

/-- (helper) Some set of `j` of the `J` states holds at least the share `j / J` of the seats. -/
theorem fullest_states {N J : ℕ} (st : Fin N → Fin J) (j : ℕ) (hj : j ≤ J) :
    ∃ S : Finset (Fin J), #S = j ∧ j * N ≤ J * #(seatsIn st S) := by
  sorry

/-- (definition) The threat of Section S8.9, "States and units", part 1, for `J` states: some number of seats, some
placement of them on the states, and some quorum are safe and live against every `j` compelled states, whose seats are
all captured, while any `j'` others are cut off, their seats down (fewer than `j` or `j'` included). -/
def Withstands (J j j' : ℕ) : Prop :=
  ∃ (N Q : ℕ) (st : Fin N → Fin J), Q ≤ N ∧ ∀ S D : Finset (Fin J), #S ≤ j → #D ≤ j' →
    SafeFor Q (seatsIn st S) ∧ LiveFor Q (seatsIn st (S ∪ D))

/-- **How many states must hold seats (Section S8.9, "States and units", part 1).** Seats are placed on `J` states. A
quorum is safe and live against every `j` compelled states, whose seats are all captured, while any `j'` others are cut
off, their seats down (fewer than `j` or `j'` included), for some number of seats, some placement, and some quorum
exactly when `J ≥ 3 j + 2 j' + 1`. The number of seats does not help. -/
theorem states_iff (J j j' : ℕ) : Withstands J j j' ↔ 3 * j + 2 * j' + 1 ≤ J := by
  sorry

/-- **The most compelled states that a placement holds against (Section S8.9, part 1).** With none cut off, some
placement of seats on `J ≥ 1` states and some quorum hold against every `j` compelled states exactly when `j ≤ ⌊(J − 1)
/ 3⌋`. -/
theorem states_most (J j : ℕ) (hJ : 1 ≤ J) : Withstands J j 0 ↔ j ≤ (J - 1) / 3 := by
  sorry

/-- (definition) The seats that a state reaches: those that answer to it. -/
def reached {N J : ℕ} (answers : Fin N → Finset (Fin J)) (c : Fin J) : Finset (Fin N) :=
  univ.filter fun i => c ∈ answers i

/-- (definition) The threat of part 2: every seat of some number of seats answers to `d` different states of `J`, a
compelled state captures every seat that answers to it, and some quorum is safe and live against any one compelled
state. -/
def WithstandsOne (J d : ℕ) : Prop :=
  ∃ (N Q : ℕ) (answers : Fin N → Finset (Fin J)), 0 < N ∧ Q ≤ N ∧ (∀ i, #(answers i) = d) ∧
    ∀ c, SafeFor Q (reached answers c) ∧ LiveFor Q (reached answers c)

/-- **Seats that answer to several states (Section S8.9, "States and units", part 2).** Every seat answers to `d ≥ 1`
different states: its host, its operator's state of incorporation, its keyholders' residence. A compelled state captures
every seat that answers to it. Some placement of some seats and some quorum are safe and live against any one compelled
state exactly when `J ≥ 3 d + 1`. -/
theorem reach_iff (J d : ℕ) (hd : 1 ≤ d) : WithstandsOne J d ↔ 3 * d + 1 ≤ J := by
  sorry

/-- **The text's counts of states (Section S8.9).** One compelled state asks for four states, two for seven, and three
for ten. If host, incorporation, and residence may all differ, `d = 3`, one compelled state asks for ten; if a rule
keeps the three in one state, `d = 1`, for four again. -/
theorem worked_states (J : ℕ) :
    (Withstands J 1 0 ↔ 4 ≤ J) ∧ (Withstands J 2 0 ↔ 7 ≤ J) ∧ (Withstands J 3 0 ↔ 10 ≤ J) ∧
      (WithstandsOne J 3 ↔ 10 ≤ J) ∧ (WithstandsOne J 1 ↔ 4 ≤ J) := by
  sorry

/-- (helper) Part 3 of "States and units" in counts. The states hold `seats c` seats, `N`
in all. The function is to be safe and live, `N ≥ 3 F + 2 ℓ + 1`, when these are added up: a coalition of `m` counted
and `x` hidden units at the cap of `c` seats and the room `R` that it fills, with the seats of any `j` compelled states,
are captured; and the seats of any `j'` other states cut off, with the `reb` seats rebuilding, at least the share `a` of
all, are down. `U` units hold seats, at most `c` each beside the room (Proposition 12.8). With
`κ = 1 − 3 j / J − 2 j' / J − 2 a`: then `κ > 0`, and `U > 3 (m + x) / κ`, whatever `N` and whatever the cap. -/
theorem units_floor_counts (J j j' : ℕ) (seats : Fin J → ℕ) (m x c R reb U : ℕ) (a : ℝ)
    (ha : 0 ≤ a) (hreb : a * ∑ i, seats i ≤ reb)
    (hfit : ∀ S D : Finset (Fin J), Disjoint S D → #S ≤ j → #D ≤ j' →
      3 * ((m + x) * c + R + ∑ i ∈ S, seats i) + 2 * (∑ i ∈ D, seats i + reb) + 1 ≤ ∑ i, seats i)
    (hU : ∑ i, seats i ≤ c * U + R) :
    0 < 1 - 3 * (j : ℝ) / J - 2 * j' / J - 2 * a ∧
      3 * ((m : ℝ) + x) / (1 - 3 * (j : ℝ) / J - 2 * j' / J - 2 * a) < U := by
  sorry

/-- **How many units must hold seats (Section S8.9, "States and units", part 3).** The seats are the set `E`; `st` is
the state of each and `u` its unit. `room`: the seats that newcomers may hold beyond the caps, which the coalition
fills. Each unit holds at most `c` seats beside the room. The function is to be safe and live, by one quorum `Q`, when
these are added up, as the table of Section 12.6 adds them: a coalition of `m` counted and `x` hidden units at `c` seats
each, the room, and the seats of any `j` compelled states, all captured; and the seats of any `j'` other states cut off,
with `reb` seats rebuilding, at least the share `a` of all, all down. With `κ = 1 − 3 j / J − 2 j' / J − 2 a`: then `κ >
0`, so that at `κ ≤ 0` no number of seats does it; and more than `3 (m + x) / κ` units hold seats, whatever the number
of seats and whatever the cap. -/
theorem units_floor {α ι : Type*} [DecidableEq α] [DecidableEq ι] (J j j' : ℕ) (E room : Finset α) (st : α → Fin J)
    (u : α → ι) (m x c reb Q : ℕ) (a : ℝ) (ha : 0 ≤ a) (hreb : a * #E ≤ reb) (hroom : room ⊆ E)
    (hcap : ∀ i, #{y ∈ E \ room | u y = i} ≤ c)
    (hfit : ∀ S D : Finset (Fin J), Disjoint S D → #S ≤ j → #D ≤ j' →
      (m + x) * c + #room + #{y ∈ E | st y ∈ S} + #E < 2 * Q ∧
        (m + x) * c + #room + #{y ∈ E | st y ∈ S} + (#{y ∈ E | st y ∈ D} + reb) + Q ≤ #E) :
    0 < 1 - 3 * (j : ℝ) / J - 2 * j' / J - 2 * a ∧
      3 * ((m : ℝ) + x) / (1 - 3 * (j : ℝ) / J - 2 * j' / J - 2 * a) < #((E \ room).image u) := by
  sorry

/-- **The units of the text (Section S8.9).** One of `18` states compelled, a tenth of the seats rebuilding, a coalition
of six counted units and one missed: `3 (m + x) / κ` lies between `33` and `34`. So no cap brings the units below `34`.
-/
theorem worked_units (U : ℕ)
    (hU : 3 * (((6 : ℕ) : ℝ) + (1 : ℕ)) /
      (1 - 3 * ((1 : ℕ) : ℝ) / (18 : ℕ) - 2 * ((0 : ℕ) : ℝ) / (18 : ℕ) - 2 * (1 / 10)) < U) : 34 ≤ U := by
  sorry

/-- **The chance of a compromise (Section S8.9).** A chance of `1/1000` a day is `0.31` a year. And one theft in `13`
operator-years puts the one-sided `95%` upper limit below `1/1000` a day: at that rate or more, `4,745` days bring at
most one theft with chance at most `e^{−4.745} (1 + 4.745) < 1/20`. -/
theorem worked_compromise :
    |(1 - (1 - 1 / 1000) ^ 365 : ℝ) - 31 / 100| < 1 / 200 ∧ (13 * 365 / 1000 : ℝ) = 4745 / 1000 ∧
      Real.exp (-(4745 / 1000)) * (1 + 4745 / 1000) < 1 / 20 := by
  sorry

end States

/-! ### 2. Compute outside -/

section Outside

variable {P : Type*} [Fintype P]

/-- (definition) What may run outside in a round. Party `p` had `r p` units of work refused, and `n p` of them, an
amount of work, run outside on `ops p` operations, at least `w` a unit; the compute outside that takes refused work
delivers at most `C` operations. -/
structure Outside (r : P → ℝ) (w C : ℝ) (n ops : P → ℝ) : Prop where
  /-- Amounts are not negative. -/
  nonneg : ∀ p, 0 ≤ n p
  /-- Only refused work moves. -/
  refused : ∀ p, n p ≤ r p
  /-- Each unit needs at least `w` operations. -/
  needs : ∀ p, w * n p ≤ ops p
  /-- The capacity outside. -/
  capacity : ∑ p, ops p ≤ C

/-- (definition) The charge of the work outside: a unit of party `p` is charged `γ + u p` if `p` is among the
adversary's parties `A`, and `u p` if not. -/
noncomputable def outsideCharge (γ : ℝ) (u : P → ℝ) (A : Finset P) (n : P → ℝ) : ℝ := by
  classical exact ∑ p, n p * ((if p ∈ A then γ else 0) + u p)

/-- (helper) One party alone sends work outside. -/
theorem outside_single [DecidableEq P] (r : P → ℝ) (w C : ℝ) (hw : 0 < w) (hr : ∀ p, 0 ≤ r p) (q : P) (y : ℝ)
    (hy : 0 ≤ y) (hyr : y ≤ r q) (hyC : y ≤ C / w) : Outside r w C (Pi.single q y) (Pi.single q (w * y)) := by
  sorry

/-- (helper) Its charge. -/
theorem charge_single [DecidableEq P] (γ : ℝ) (u : P → ℝ) (A : Finset P) (q : P) (hq : q ∈ A) (y : ℝ) :
    outsideCharge γ u A (Pi.single q y) = (γ + u q) * y := by
  sorry

/-- **What a bound on outside compute certifies, part 1 (Section S8.9, "Uncovered compute").** At most `min (r, C / w)`
of the refused units run outside, and with `ū` at least every party's own charge `u p`, their charge is at most
`(γ + ū) min (r, C / w)`, whoever the adversary's parties are. -/
theorem outside_le (r n ops u : P → ℝ) (w C γ ubar : ℝ) (A : Finset P) (hw : 0 < w) (hγ : 0 ≤ γ) (hu : ∀ p, u p ≤ ubar)
    (hu0 : 0 ≤ ubar) (h : Outside r w C n ops) :
    ∑ p, n p ≤ min (∑ p, r p) (C / w) ∧ outsideCharge γ u A n ≤ (γ + ubar) * min (∑ p, r p) (C / w) := by
  sorry

/-- **Part 1 is attained.** If every unit needs exactly `w` and one party `q` of the adversary's, with the largest `u
p`, has refused work for all the capacity, `C / w ≤ r q`, then `min (r, C / w)` units can run outside at the whole
charge. -/
theorem outside_attained (r u : P → ℝ) (w C γ : ℝ) (A : Finset P) (hw : 0 < w) (hC : 0 ≤ C) (hr : ∀ p, 0 ≤ r p) (q : P)
    (hq : q ∈ A) (hqC : C / w ≤ r q) :
    ∃ n ops : P → ℝ, Outside r w C n ops ∧ (∀ p, ops p = w * n p) ∧ ∑ p, n p = min (∑ p, r p) (C / w) ∧
      outsideCharge γ u A n = (γ + u q) * min (∑ p, r p) (C / w) := by
  sorry

/-- **Part 2: the share of all refused work.** If the refused amounts, `C`, and `w` are all that is known, then for
`0 < ℓ < 1` the share of the refused work that runs outside is certified to be at most `ℓ`, that is, it is so in every
case that the knowledge allows, exactly when `C ≤ ℓ w r`. Read for a class of work with its own `r` and `w` it is the
same. -/
theorem capacity_share_iff (r : P → ℝ) (w C l : ℝ) (hw : 0 < w) (hC : 0 ≤ C) (hr : ∀ p, 0 ≤ r p) (hr0 : 0 < ∑ p, r p)
    (hl1 : l < 1) :
    (∀ n ops : P → ℝ, Outside r w C n ops → (∑ p, n p) / ∑ p, r p ≤ l) ↔ C ≤ l * w * ∑ p, r p := by
  sorry

/-- **Part 2: one party's share.** The share of party `q`'s refused work that runs outside is certified to be at most
`ℓ` exactly when `C ≤ ℓ w r_q`, with `q`'s own refused work on the right and not all of it. -/
theorem capacity_party_iff (r : P → ℝ) (w C l : ℝ) (hw : 0 < w) (hC : 0 ≤ C) (hr : ∀ p, 0 ≤ r p) (q : P) (hq : 0 < r q)
    (hl1 : l < 1) :
    (∀ n ops : P → ℝ, Outside r w C n ops → n q / r q ≤ l) ↔ C ≤ l * w * r q := by
  sorry

/-- **Part 3: when refusing everything is certified to be the less dangerous plan.** Let party `q` be the adversary's,
with the largest `u p`, and let `C / w` be at most its refused demand. Then the charge of the work outside is certified
to stay below a charge `V`, that of serving everything, `m γ ῑ + U`, exactly when `(γ + max u) C / w < V`. -/
theorem refuse_safer_iff (r u : P → ℝ) (w C γ V : ℝ) (A : Finset P) (hw : 0 < w) (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (hr : ∀ p, 0 ≤ r p) (q : P) (hq : q ∈ A) (hu : ∀ p, u p ≤ u q) (hu0 : 0 ≤ u q) (hqC : C / w ≤ r q) :
    (∀ n ops : P → ℝ, Outside r w C n ops → outsideCharge γ u A n < V) ↔ (γ + u q) * (C / w) < V := by
  sorry

/-- **The text's figures for compute.** At `73,700` tokens in and `14,800` out a second for a node of eight processors,
a billion calls a day of `1,000` tokens in and `100` out need `1,882` processors. `10²⁶` operations at `1.979 × 10¹⁵` a
second take `6,498` processors for `90` days and `1,602` for a year. -/
theorem worked_compute :
    |((10 ^ 9 * 1000 : ℝ) / (73700 * 86400) + 10 ^ 9 * 100 / (14800 * 86400)) * 8 - 1882| < 1 / 2 ∧
      |(10 ^ 26 : ℝ) / (1979 * 10 ^ 12 * (90 * 86400)) - 6498| < 1 / 2 ∧
      |(10 ^ 26 : ℝ) / (1979 * 10 ^ 12 * (365 * 86400)) - 1602| < 1 / 2 := by
  sorry

end Outside

/-! ### 3. Terms and intervals -/

section Terms

/-- **A chain of decisions under one meter (Section S8.9, "Terms and intervals", part 1).** Decision `i` of `n + 1`
starts at `S i` and its term ends at `E i`; `use i` is the exposure let through under it, by the time of its effects,
which end by `E i + B` (Proposition 12.20). One meter lets through at most `e` a unit of time, however many decisions
are live. Then the chain's use is at most the reservation `e` from the start of the first to the end of the last term
and its margin, `E n + B`. -/
theorem chain_one_meter (n : ℕ) (S E : ℕ → ℝ) (B e : ℝ) (use : ℕ → Measure ℝ) (hS : ∀ i ≤ n, S 0 ≤ S i)
    (hE : ∀ i ≤ n, E i ≤ E n) (hspan : S 0 ≤ E n + B) (hown : ∀ i ≤ n, use i (Set.Icc (S i) (E i + B))ᶜ = 0)
    (hmeter : ∀ s t, s ≤ t → ∑ i ∈ range (n + 1), use i (Set.Icc s t) ≤ ENNReal.ofReal (e * (t - s))) :
    ∑ i ∈ range (n + 1), use i Set.univ ≤ ENNReal.ofReal (e * (E n + B - S 0)) := by
  sorry

/-- **The renewals' charges (part 1).** The first decision is charged for its term and the margin, and each renewal only
for the time that it adds. That is the chain's reservation: the margin `B` is charged once. -/
theorem chain_charge (n : ℕ) (S : ℝ) (E : ℕ → ℝ) (B e : ℝ) :
    e * (E 0 + B - S) + ∑ i ∈ range n, e * (E (i + 1) - E i) = e * (E n + B - S) := by
  sorry

/-- **A meter for each decision charges the margin each time (part 1).** Let decision `i + 1` start when the term of
decision `i` ends. If each decision has a meter of its own, all together can let through `e` times the whole time and
`n + 1` margins, in place of one. -/
theorem chain_each_meter (n : ℕ) (S E : ℕ → ℝ) (B e : ℝ) (he : 0 ≤ e) (hB : 0 ≤ B) (hSE : ∀ i, S i ≤ E i)
    (hnext : ∀ i, S (i + 1) = E i) :
    ∃ use : ℕ → Measure ℝ, (∀ i, use i (Set.Icc (S i) (E i + B))ᶜ = 0) ∧
      (∀ i s t, s ≤ t → use i (Set.Icc s t) ≤ ENNReal.ofReal (e * (t - s))) ∧
      ∑ i ∈ range (n + 1), use i Set.univ = ENNReal.ofReal (e * (E n - S 0 + (n + 1) * B)) := by
  sorry

/-- **A term that ends before the round does (part 2).** The ledger charges a decision for every round in which it can
have effects, from its start `S` until `E + B`. Rounds last `T`, and round `k` runs from `k T` to `(k + 1) T`. No round
from `m` on is charged exactly when the term ends at least `B` before the end of round `m − 1`, `E + B ≤ m T`. -/
theorem rounds_charged_iff (S E B T : ℝ) (m : ℤ) (hT : 0 < T) (hS : S < E + B) :
    (∀ t, S ≤ t → t < E + B → ⌊t / T⌋ < m) ↔ E + B ≤ m * T := by
  sorry

/-- **The longest interval (part 3).** With the margin `B = 2 R + I (1 / r − 1) + D` of Section 12.2, for a count that
may run at the share `r < 1` of true time, a decision that ends `B` before its round does gives up at most the share `ς`
of the round, `B ≤ ς T_r`, exactly when `I ≤ (ς T_r − 2 R − D) / (1 / r − 1)`. -/
theorem interval_iff (R D I r sh Tr : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    2 * R + I * (1 / r - 1) + D ≤ sh * Tr ↔ I ≤ (sh * Tr - 2 * R - D) / (1 / r - 1) := by
  sorry

/-- **The text's numbers for terms and intervals.** Ten rounds at `9 × 10⁻⁶` cost `9 × 10⁻⁵`, and one more round makes
`9.9 × 10⁻⁵`. With a round of a day, a count that may run `32.5%` slow, `R = 1`, `D = 5`, and `1%` of the day given up,
the interval may be `1,780` seconds to the nearest second, and a million chips that ask three sources that often need
`1,685` answers a second, to the nearest one, in place of `50,000` at a minute. -/
theorem worked_interval :
    (10 : ℝ) * (9 / 10 ^ 6) = 9 / 10 ^ 5 ∧ (11 : ℝ) * (9 / 10 ^ 6) = 99 / 10 ^ 6 ∧
      |((1 / 100 : ℝ) * 86400 - 2 * 1 - 5) / (1 / (675 / 1000) - 1) - 1780| < 1 / 2 ∧
      |(3 * 10 ^ 6 : ℝ) / 1780 - 1685| < 1 / 2 ∧ (3 * 10 ^ 6 : ℝ) / 60 = 50000 := by
  sorry

/-- **What two devices cost in the worked round (the end of Section S8.9).** At the common cap `θ = 0.2904` and
`γ = 1/1000`, `η = γ θ`. Dates `50` rounds apart, `d_q = 1/2`, cost `η T_q / d_q = 0.029`, `3.2` times the allowance
`9/1000`, and a tenth of the allowance pays for dates `1.5` rounds apart; at a spacing of `50` it lets a configuration
carry `0.009` units. A call unchecked is charged `10⁻⁷`: a check of one in a thousand costs `10⁻⁴`, about `1%` of the
allowance; what runs in the hour after a finding, of `24,500` calls a day, costs as much again, and in a day `27%`. -/
theorem worked_devices :
    |(1 / 1000 * (2904 / 10000) * 50 / (1 / 2) : ℝ) - 29 / 1000| < 1 / 2000 ∧
      |(1 / 1000 * (2904 / 10000) * 50 / (1 / 2) / (9 / 1000) : ℝ) - 32 / 10| < 1 / 20 ∧
      |(9 / 1000 / 10 * (1 / 2) / (1 / 1000 * (2904 / 10000)) : ℝ) - 15 / 10| < 1 / 20 ∧
      (9 / 1000 / 10 * (1 / 2) / 50 / (1 / 1000) : ℝ) = 9 / 1000 ∧
      (1 / 10 ^ 7 / (1 / 1000) : ℝ) = 1 / 10 ^ 4 ∧ |(1 / 10 ^ 4 / (9 / 1000) : ℝ) - 1 / 100| < 1 / 200 ∧
      |(24500 / 24 * (1 / 10 ^ 7) : ℝ) - 1 / 10 ^ 4| < 1 / 10 ^ 5 ∧
      |(24500 * (1 / 10 ^ 7) / (9 / 1000) : ℝ) - 27 / 100| < 1 / 200 := by
  sorry

end Terms

/-! ### 4. The floor on a pool of standbys -/

section Standbys

open Veil.Panels4

variable {α : Type} [Fintype α]

/-- (definition) The chance that the count of Section S8.9 rises at an appointment: `min (1, (A − k) / e_min)` at the
count `k`, and `0` from `A` on. -/
noncomputable def rise (A emin k : ℕ) : ℝ := min 1 (((A - k : ℕ) : ℝ) / emin)

/-- (definition) The chance that the count, now at `k`, stands at `j` or more after `n` more appointments, at each of
which it rises by one with chance `rise A emin k` and otherwise stays. -/
noncomputable def countTail (A emin j : ℕ) : ℕ → ℕ → ℝ
  | 0, k => if j ≤ k then 1 else 0
  | n + 1, k => rise A emin k * countTail A emin j n (k + 1) + (1 - rise A emin k) * countTail A emin j n k

/-- (helper) A rise has a chance between zero and one. -/
theorem rise_unit (A emin k : ℕ) : 0 ≤ rise A emin k ∧ rise A emin k ≤ 1 := by
  sorry

/-- (helper) A count at `j` or more stays there. -/
theorem countTail_top (A emin j : ℕ) : ∀ n k, j ≤ k → countTail A emin j n k = 1 := by
  sorry

/-- (helper) The tail is a chance. -/
theorem countTail_nonneg (A emin j : ℕ) : ∀ n k, 0 ≤ countTail A emin j n k := by
  sorry

/-- (helper) A higher count has the larger chance to end at `j` or more. -/
theorem countTail_mono (A emin j : ℕ) : ∀ n k, countTail A emin j n k ≤ countTail A emin j n (k + 1) := by
  sorry

/-- (helper) A larger pool has the smaller chance. -/
theorem countTail_pool (A e e' j : ℕ) (he : 0 < e) (hee : e ≤ e') :
    ∀ n k, countTail A e' j n k ≤ countTail A e j n k := by
  sorry

/-- (helper) A chance over appointments is at most one. -/
theorem seqChance_one (P : Veil.Process α) (E : List α → Prop) : ∀ n h, seqChance P E n h ≤ 1 := by
  sorry

/-- (helper) One appointment splits by the mark. -/
theorem mark_split (P : Veil.Process α) (mark : α → Bool) (h : List α) (a b : ℝ) :
    ∑ x, P.law h.reverse x * (if mark x then a else b) =
      (∑ x, if mark x then P.law h.reverse x else 0) * a + (1 - ∑ x, if mark x then P.law h.reverse x else 0) * b := by
  sorry

/-- (helper) The count over a general number `M h` of marked standbys that hold seats: it rises by at most one, at a
marked appointment only, and an appointment is marked with chance at most `(A − M h) / e_min`. -/
theorem count_le_of_steps (P : Veil.Process α) (mark : α → Bool) (M : List α → ℕ)
    (hM : ∀ h x, M (h ++ [x]) ≤ M h + if mark x then 1 else 0) (A emin j : ℕ)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) ≤ rise A emin (M h)) :
    ∀ n h, (∀ t ≤ h.length, M (h.take t) < j) →
      seqChance P (fun g => ∃ t ≤ g.length, j ≤ M (g.take t)) n h ≤ countTail A emin j n (M h) := by
  sorry

/-- (helper) With equality at every step the two chances are the same. -/
theorem count_eq_of_steps (P : Veil.Process α) (mark : α → Bool) (M : List α → ℕ)
    (hM : ∀ h x, M (h ++ [x]) = M h + if mark x then 1 else 0) (A emin j : ℕ)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) = rise A emin (M h)) :
    ∀ n h, seqChance P (fun g => ∃ t ≤ g.length, j ≤ M (g.take t)) n h = countTail A emin j n (M h) := by
  sorry

omit [Fintype α] in
/-- (helper) A new appointment adds at most itself to the marked standbys that hold seats. -/
theorem markedHeld_step (mark : α → Bool) (held : List α → Finset ℕ) (hheld_lt : ∀ h i, i ∈ held h → i < h.length)
    (hheld_prefix : ∀ g k i, i ∈ held g → i < k → k ≤ g.length → i ∈ held (g.take k)) (h : List α) (x : α) :
    markedHeld mark held (h ++ [x]) ≤ markedHeld mark held h + if mark x then 1 else 0 := by
  sorry

/-- **A sharper bound for standbys (Section S8.9, "The floor on a pool of standbys", part 1).** Appointments, standbys,
and seats as in part 5(b) of Proposition 12.15 (`Veil.Review7.sequence_union_bound_warm`): `held h` are the appointments
whose standbys hold seats after the history `h`, `inc h` the marked standbys that held seats at the start and still do,
`h₀` at first, each eligible pool `e h` has at least `e_min` members, and an appointment brings a marked standby with
chance at most `(A − M) / e`, with `M` the marked standbys that hold seats. Then the chance that at some moment `j` or
more marked standbys hold seats at once is at most the chance that a count which starts at `h₀`, and rises by one with
chance `min (1, (A − k) / e_min)` at the count `k`, stands at `j` or more after the `n` appointments. -/
theorem standby_count_le (P : Veil.Process α) (mark : α → Bool) (held : List α → Finset ℕ) (inc : List α → ℕ) (h₀ : ℕ)
    (hinc0 : inc [] = h₀) (hinc : ∀ h x, inc (h ++ [x]) ≤ inc h) (hheld_lt : ∀ h i, i ∈ held h → i < h.length)
    (hheld_prefix : ∀ g k i, i ∈ held g → i < k → k ≤ g.length → i ∈ held (g.take k))
    (e : List α → ℕ) (A emin n j : ℕ) (hemin : 0 < emin) (he : ∀ h, emin ≤ e h)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) ≤
      ((A - (inc h + markedHeld mark held h) : ℕ) : ℝ) / e h) :
    seqChance P (fun g => ∃ t ≤ g.length, j ≤ inc (g.take t) + markedHeld mark held (g.take t)) n [] ≤
      countTail A emin j n h₀ := by
  sorry

omit [Fintype α] in
/-- (helper) If nobody leaves, every appointment's mark is counted. -/
theorem markedHeld_all (mark : α → Bool) (h : List α) (x : α) :
    markedHeld mark (fun g => range g.length) (h ++ [x]) =
      markedHeld mark (fun g => range g.length) h + if mark x then 1 else 0 := by
  sorry

/-- **The bound of part 1 is attained.** If no standby leaves its seat, and every eligible pool has exactly `e_min`
members, all marked standbys that hold no seat among them, so that an appointment brings a marked one with chance
exactly `(A − M) / e_min`, the two chances are the same. -/
theorem standby_count_attained (P : Veil.Process α) (mark : α → Bool) (h₀ A emin n j : ℕ)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) =
      ((A - (h₀ + markedHeld mark (fun g => range g.length) h) : ℕ) : ℝ) / emin) :
    seqChance P (fun g => ∃ t ≤ g.length, j ≤ h₀ + markedHeld mark (fun g => range g.length) (g.take t)) n [] =
      countTail A emin j n h₀ := by
  sorry

/-- (definition) The count as a sequence of appointments: an appointment is marked with chance `rise` at the count so
far. -/
noncomputable def countProcess (A emin h₀ : ℕ) : Veil.Process Bool where
  law := fun h b => if b then rise A emin (h₀ + h.countP id) else 1 - rise A emin (h₀ + h.countP id)
  nonneg := fun h b => by
    have := rise_unit A emin (h₀ + h.countP id)
    split_ifs <;> linarith
  total := fun h => by simp

/-- **The sharper bound is below that of Proposition 12.15(5b) (part 1).** The count is itself a sequence of
appointments of the kind that part 5(b) bounds. -/
theorem count_le_union (h₀ A emin n j : ℕ) (hemin : 0 < emin) :
    countTail A emin j n h₀ ≤ ∑ g ∈ range (min h₀ j + 1),
      ((n.choose (j - g) : ℝ) * ∏ l ∈ Ico g j, ((A - l : ℕ) : ℝ) / emin) := by
  sorry

/-- **The floor that keeps two marked standbys apart (Section S8.9, part 2).** Under the premises of Proposition
12.15(5b) from a start with no marked standby seated, a pool of at least `√(n (n − 1) A (A − 1) / (2 t))` eligible
standbys keeps the chance that two marked ones ever hold seats at once within `t`. -/
theorem standby_floor (P : Veil.Process α) (mark : α → Bool) (held : List α → Finset ℕ)
    (hheld_lt : ∀ h i, i ∈ held h → i < h.length)
    (hheld_prefix : ∀ g k i, i ∈ held g → i < k → k ≤ g.length → i ∈ held (g.take k))
    (e : List α → ℕ) (A emin n : ℕ) (hA : 1 ≤ A) (hemin : 0 < emin) (he : ∀ h, emin ≤ e h)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) ≤ ((A - markedHeld mark held h : ℕ) : ℝ) / e h)
    (t : ℝ) (ht : 0 < t) (hfloor : √((n : ℝ) * (n - 1) * A * (A - 1) / (2 * t)) ≤ emin) :
    seqChance P (EverAtOnce mark held 2) n [] ≤ t := by
  sorry

/-- (helper) The count's chance of two from none, for five marked standbys. -/
theorem countTail_two (e : ℕ) (he : 5 ≤ e) (n : ℕ) :
    countTail 5 e 2 n 0 = 1 - 5 * (1 - 4 / (e : ℝ)) ^ n + 4 * (1 - 5 / (e : ℝ)) ^ n := by
  sorry

/-- **The text's numbers for the pool of standbys.** Five marked standbys, a pool of at least `27`, six appointments:
the bound of part 5(b) is `0.4115`, and the sharper one `0.2601`. -/
theorem worked_standby_bound :
    |((Nat.choose 6 2 : ℕ) : ℝ) * ∏ l ∈ range 2, ((5 - l : ℕ) : ℝ) / (27 : ℕ) - 4115 / 10 ^ 4| < 1 / (2 * 10 ^ 4) ∧
      |countTail 5 27 2 6 0 - 2601 / 10 ^ 4| < 1 / (2 * 10 ^ 4) := by
  sorry

/-- **The text's floors.** With five marked standbys in the pool, the sharper bound is within `1/100` exactly from a
floor of `45` eligible standbys for two appointments, `168` for six, and `409` for fourteen; within `1/2000`, from
`200`, `769`, and `1,890`. -/
theorem worked_standby_floors (e : ℕ) (he : 0 < e) :
    (countTail 5 e 2 2 0 ≤ 1 / 100 ↔ 45 ≤ e) ∧ (countTail 5 e 2 6 0 ≤ 1 / 100 ↔ 168 ≤ e) ∧
      (countTail 5 e 2 14 0 ≤ 1 / 100 ↔ 409 ≤ e) ∧ (countTail 5 e 2 2 0 ≤ 1 / 2000 ↔ 200 ≤ e) ∧
      (countTail 5 e 2 6 0 ≤ 1 / 2000 ↔ 769 ≤ e) ∧ (countTail 5 e 2 14 0 ≤ 1 / 2000 ↔ 1890 ≤ e) := by
  sorry

/-- **The floors of part 2 in the text.** `45`, `174`, `427`, `200`, `775`, and `1,908` are the least whole numbers at
least `√(n (n − 1) A (A − 1) / (2 t))` for `A = 5`, two, six, and fourteen appointments, and `t = 1/100` and `1/2000`.
-/
theorem worked_floor_roots (e : ℕ) :
    (√((2 : ℝ) * (2 - 1) * 5 * (5 - 1) / (2 * (1 / 100))) ≤ e ↔ 45 ≤ e) ∧
      (√((6 : ℝ) * (6 - 1) * 5 * (5 - 1) / (2 * (1 / 100))) ≤ e ↔ 174 ≤ e) ∧
      (√((14 : ℝ) * (14 - 1) * 5 * (5 - 1) / (2 * (1 / 100))) ≤ e ↔ 427 ≤ e) ∧
      (√((2 : ℝ) * (2 - 1) * 5 * (5 - 1) / (2 * (1 / 2000))) ≤ e ↔ 200 ≤ e) ∧
      (√((6 : ℝ) * (6 - 1) * 5 * (5 - 1) / (2 * (1 / 2000))) ≤ e ↔ 775 ≤ e) ∧
      (√((14 : ℝ) * (14 - 1) * 5 * (5 - 1) / (2 * (1 / 2000))) ≤ e ↔ 1908 ≤ e) := by
  sorry

end Standbys

/-! ### 5. Parts from several makers -/

section Makers

/-- (helper) A quantity of the past times an event whose chance given the past is at most `p`. -/
theorem past_times_event {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (g : Ω → ℝ) (hg : StronglyMeasurable[m] g) (h0 : ∀ ω, 0 ≤ g ω) (h1 : ∀ ω, g ω ≤ 1) (B : Set Ω)
    (hB : MeasurableSet B) (p : ℝ) (hp : ∀ᵐ ω ∂μ, (μ⟦B|m⟧) ω ≤ p) :
    ∫ ω, g ω * B.indicator (fun _ => (1 : ℝ)) ω ∂μ ≤ p * ∫ ω, g ω ∂μ := by
  sorry

variable {Ω : Type*}

/-- (definition) Some event `B s`, `s` in the window `W`, has happened before turn `m`. -/
def hitBefore (B : ℕ → Set Ω) (W : Finset ℕ) (m : ℕ) : Set Ω := ⋃ s ∈ W.filter (· < m), B s

/-- (definition) What the chance of a hit in the window `W` is at most, seen from turn `m`: one if there was a hit, and
else the chance that independent events of chances `p s` give over the turns that are left. -/
noncomputable def hitChance (B : ℕ → Set Ω) (p : ℕ → ℝ) (W : Finset ℕ) (m : ℕ) (ω : Ω) : ℝ :=
  1 - (hitBefore B W m)ᶜ.indicator (fun _ => ∏ s ∈ W.filter (m ≤ ·), (1 - p s)) ω

/-- (helper) It lies between zero and one. -/
theorem hitChance_unit (B : ℕ → Set Ω) (p : ℕ → ℝ) (hp0 : ∀ s, 0 ≤ p s) (hp1 : ∀ s, p s ≤ 1) (W : Finset ℕ) (m : ℕ)
    (ω : Ω) : 0 ≤ hitChance B p W m ω ∧ hitChance B p W m ω ≤ 1 := by
  sorry

/-- (helper) A turn outside the window changes nothing. -/
theorem hitChance_off (B : ℕ → Set Ω) (p : ℕ → ℝ) (W : Finset ℕ) (m : ℕ) (hm : m ∉ W) (ω : Ω) :
    hitChance B p W (m + 1) ω = hitChance B p W m ω := by
  sorry

/-- (helper) A turn in the window: with `c` the chance of no hit in the turns after it, and no hit so far. -/
theorem hitChance_on (B : ℕ → Set Ω) (p : ℕ → ℝ) (W : Finset ℕ) (m : ℕ) (hm : m ∈ W) (ω : Ω) :
    hitChance B p W (m + 1) ω = 1 - (hitBefore B W m)ᶜ.indicator (fun _ => ∏ s ∈ W.filter (m + 1 ≤ ·), (1 - p s)) ω +
        (hitBefore B W m)ᶜ.indicator (fun _ => ∏ s ∈ W.filter (m + 1 ≤ ·), (1 - p s)) ω *
          (B m).indicator (fun _ => (1 : ℝ)) ω ∧
      hitChance B p W m ω = 1 - (hitBefore B W m)ᶜ.indicator (fun _ => ∏ s ∈ W.filter (m + 1 ≤ ·), (1 - p s)) ω +
        p m * (hitBefore B W m)ᶜ.indicator (fun _ => ∏ s ∈ W.filter (m + 1 ≤ ·), (1 - p s)) ω := by
  sorry

/-- **Breaks that come round after round, given all that happened before.** `𝒢 t` is everything that has happened before
round `t`, and `B t k` a break of maker `k`'s parts in round `t`. Given `𝒢 t`, whatever the past, all makers of any set
`S` break in round `t` with chance at most `∏_{k ∈ S} p k`; for one maker, at most `p k`. Then, for windows `W k` of
rounds, the chance that every maker breaks at least once in its window is at most what independent breaks of chances `p
k` in each round give. This is the step of the proof that draws the breaks as thinnings of independent processes. -/
theorem windows_le {κ : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (𝒢 : ℕ → MeasurableSpace Ω) (h𝒢 : ∀ t, 𝒢 t ≤ mΩ) (hmono : Monotone 𝒢) (B : ℕ → κ → Set Ω) (p : κ → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (hB : ∀ t k, MeasurableSet[𝒢 (t + 1)] (B t k))
    (hbound : ∀ t (S : Finset κ), ∀ᵐ ω ∂μ, (μ⟦⋂ k ∈ S, B t k|𝒢 t⟧) ω ≤ ∏ k ∈ S, p k) (W : κ → Finset ℕ) :
    μ.real {ω | ∀ k, ∃ t ∈ W k, ω ∈ B t k} ≤ ∏ k, (1 - (1 - p k) ^ #(W k)) := by
  sorry

/-- (definition) The parts of maker `i` are broken in round `t`: one of its breaks came in a round `s ≤ t`, and its
repair, within `v i` rounds, may not be done, `t < s + v i`. -/
def brokenIn {n : ℕ} (B : ℕ → Fin n → Set Ω) (v : Fin n → ℕ) (t : ℕ) (i : Fin n) : Set Ω :=
  {ω | ∃ s ≤ t, t < s + v i ∧ ω ∈ B s i}

/-- **Makers whose parts must all pass, on a grid of rounds (Section S8.9, "Parts from several makers").** `B t i`: a
break of maker `i`'s parts comes in round `t`. Given everything that has happened before a round, `𝒢 t`, any set `S` of
makers all break in it with chance at most `∏_{i ∈ S} p i`; a break is repaired within `v i` rounds; none is broken at
the start. Then the chance that in some round of the first `T` all `n` makers' parts are broken at once is at most
`Σ_i T p_i ∏_{k ≠ i} (1 − (1 − p_k)^{v_k})`. -/
theorem makers_all_down {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (𝒢 : ℕ → MeasurableSpace Ω) (h𝒢 : ∀ t, 𝒢 t ≤ mΩ) (hmono : Monotone 𝒢) (B : ℕ → Fin n → Set Ω) (p : Fin n → ℝ)
    (v : Fin n → ℕ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hB : ∀ t i, MeasurableSet[𝒢 (t + 1)] (B t i))
    (hbreak : ∀ t (S : Finset (Fin n)), ∀ᵐ ω ∂μ, (μ⟦⋂ i ∈ S, B t i|𝒢 t⟧) ω ≤ ∏ i ∈ S, p i) (T : ℕ) :
    μ.real {ω | ∃ t < T, ∀ i, ω ∈ brokenIn B v t i} ≤
      ∑ i, T * p i * ∏ k ∈ univ.erase i, (1 - (1 - p k) ^ v k) := by
  sorry

/-- (helper) The formula on a grid of rounds that last `δ`, with chances `1 − exp (−λ_i δ)`. -/
theorem makers_grid {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (𝒢 : ℕ → MeasurableSpace Ω) (h𝒢 : ∀ t, 𝒢 t ≤ mΩ) (hmono : Monotone 𝒢) (B : ℕ → Fin n → Set Ω) (lam : Fin n → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (v : Fin n → ℕ) (hlam : ∀ i, 0 ≤ lam i) (hB : ∀ t i, MeasurableSet[𝒢 (t + 1)] (B t i))
    (hbreak : ∀ t (S : Finset (Fin n)), ∀ᵐ ω ∂μ,
      (μ⟦⋂ i ∈ S, B t i|𝒢 t⟧) ω ≤ ∏ i ∈ S, (1 - Real.exp (-(lam i * δ)))) (T : ℕ) :
    μ.real {ω | ∃ t < T, ∀ i, ω ∈ brokenIn B v t i} ≤
      ∑ i, lam i * (T * δ) * ∏ k ∈ univ.erase i, (1 - Real.exp (-(lam k * (v k * δ)))) := by
  sorry

/-- (definition) A break of maker `i`'s parts comes from time `a` on and before time `b`. `br i` are the times of its
breaks, a random set. -/
def breaksIn {n : ℕ} (br : Fin n → Ω → Set ℝ) (i : Fin n) (a b : ℝ) : Set Ω := {ω | ∃ s ∈ br i ω, a ≤ s ∧ s < b}

/-- (definition) The parts of maker `i` are broken at time `t`: a break came at a time `s` from the start `0` to `t`,
and its repair, within `v i`, may not be done, `t < s + v i`. -/
def brokenAt {n : ℕ} (br : Fin n → Ω → Set ℝ) (v : Fin n → ℝ) (t : ℝ) (i : Fin n) : Set Ω :=
  {ω | ∃ s ∈ br i ω, 0 ≤ s ∧ s ≤ t ∧ t < s + v i}

/-- **Makers whose parts must all pass, in continuous time (Section S8.9, "Parts from several makers").** `ℱ t` is
everything that has happened before time `t`. Breaks come at a rate of at most `λ_i` for maker `i` given everything that
has happened, in this form: given `ℱ a`, all makers of any set `S` have a break from `a` on and before `b` with chance
at most `∏_{i ∈ S} (1 − exp (−λ_i (b − a)))`. A break is repaired within `v i`, and none is broken at the start. Then
the chance that at some time before `T` all `n` makers' parts are broken at once is at most
`Σ_i λ_i T ∏_{k ≠ i} (1 − exp (−λ_k v_k))`. -/
theorem makers_at_once {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (ℱ : ℝ → MeasurableSpace Ω) (hℱ : ∀ t, ℱ t ≤ mΩ) (hmono : Monotone ℱ) (br : Fin n → Ω → Set ℝ) (lam v : Fin n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hv : ∀ i, 0 ≤ v i) (hB : ∀ i a b, 0 ≤ a → a < b → MeasurableSet[ℱ b] (breaksIn br i a b))
    (hrate : ∀ a b, 0 ≤ a → a < b → ∀ S : Finset (Fin n), ∀ᵐ ω ∂μ,
      (μ⟦⋂ i ∈ S, breaksIn br i a b|ℱ a⟧) ω ≤ ∏ i ∈ S, (1 - Real.exp (-(lam i * (b - a))))) (T : ℝ) (hT : 0 ≤ T) :
    μ.real {ω | ∃ t, 0 ≤ t ∧ t < T ∧ ∀ i, ω ∈ brokenAt br v t i} ≤
      ∑ i, lam i * T * ∏ k ∈ univ.erase i, (1 - Real.exp (-(lam k * v k))) := by
  sorry

/-- **The text's numbers for makers.** At five breaks in `22` maker-years, a term of `100` days, and repair within two
months, the bound is `0.062` for one maker, `0.0046` for two, and `0.00026` for three. So a share of `1/2000` takes
three. -/
theorem worked_makers (lam T v : ℝ) (hlam : lam = 5 / 22) (hT : T = 100 / 365) (hv : v = 1 / 6) :
    |lam * T - 62 / 1000| < 1 / 2000 ∧
      |2 * (lam * T * (1 - Real.exp (-(lam * v)))) - 46 / 10 ^ 4| < 1 / (2 * 10 ^ 4) ∧
      |3 * (lam * T * (1 - Real.exp (-(lam * v))) ^ 2) - 26 / 10 ^ 5| < 1 / (2 * 10 ^ 5) ∧
      3 * (lam * T * (1 - Real.exp (-(lam * v))) ^ 2) < 1 / 2000 ∧
      1 / 2000 < 2 * (lam * T * (1 - Real.exp (-(lam * v)))) := by
  sorry

end Makers

/-! ### 6. Failures that show nothing, the form of Section 7, and a reporting channel -/

section Remarks

variable {Ω : Type*}

/-- (helper) Two laws differ on any event by at most half of Mathlib's `tvDist`, which counts the excess on both sides.
-/
theorem event_gap_le {mΩ : MeasurableSpace Ω} (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (E : Set Ω) (hE : MeasurableSet E) : P.real E - Q.real E ≤ tvDist P Q / 2 := by
  sorry

/-- **Failures that show nothing (Section S9.11, after "Two jobs for `δ`").** `T` is the law of all that is observed
when a premise is true, and `F` its law when the premise is false; they differ by at most `tv` in total variation (half
of Mathlib's `tvDist`). A rule that certifies the premise on the records in `R`, and does so with chance at most `α`
when it is false, certifies it with chance at most `α + tv` when it is true. -/
theorem silent_failure_two_point {mΩ : MeasurableSpace Ω} (T F : Measure Ω) [IsProbabilityMeasure T]
    [IsProbabilityMeasure F] (tv α : ℝ) (htv : tvDist T F / 2 ≤ tv) (R : Set Ω) (hR : MeasurableSet R)
    (hα : F.real R ≤ α) : T.real R ≤ α + tv := by
  sorry

/-- **A clean record of use bounds only a product (Section S9.11).** Each of `N` calls is an attempt with chance
`share`, escapes with chance `escape`, and then harms with chance `potency`, call by call on independent coins. The
chance of a clean record depends on the three only through their product. If no call is an attempt it is one, whatever
the potency. -/
theorem clean_record_product (share escape potency : unitInterval) (N : ℕ) :
    LedgerSpace.coins (share * escape * potency) {ω | ∀ i < N, ω i = false} =
        ENNReal.ofReal ((1 - (share : ℝ) * escape * potency) ^ N) ∧
      (share = 0 → LedgerSpace.coins (share * escape * potency) {ω | ∀ i < N, ω i = false} = 1) := by
  sorry

/-- **The attempts that a potency of `10⁻⁷` asks for (Section S9.11).** If each attempt that escapes harms with chance
`10⁻⁷`, then `87` million of them or more do no harm with chance at most `1/6000`, and `86.9` million or fewer with
more. -/
theorem worked_attempts (n : ℕ) :
    (87000000 ≤ n → (1 - 1 / 10 ^ 7 : ℝ) ^ n ≤ 1 / 6000) ∧ (n ≤ 86900000 → 1 / 6000 < (1 - 1 / 10 ^ 7 : ℝ) ^ n) := by
  sorry

/-- (definition) The chance that all `k` checks pass an attempt, when check `i` passes with chance `q i` in all: a round
is blind with chance `s`, and then every check passes; in any other round they pass independently, check `i` with chance
`(q i − s) / (1 − s)`. With the same `ρ` for every check it is the form `s + (1 − s) ρ^k` of Section 7. -/
noncomputable def allPass (q : ℕ → ℝ) (k : ℕ) (s : ℝ) : ℝ := s + (1 - s) * ∏ i ∈ range k, ((q i - s) / (1 - s))

/-- (helper) The chance that some check refuses. -/
theorem allPass_step (q : ℕ → ℝ) (k : ℕ) (s : ℝ) (hs : s < 1) :
    1 - allPass q (k + 1) s = 1 - allPass q k s + (1 - q k) * ∏ i ∈ range k, ((q i - s) / (1 - s)) := by
  sorry

/-- **The checks' own rates and their joint rate fix the blind share (Section 7, the form `s + (1 − s) ρ^k`).** For two
or more checks with the same rates `q i < 1`, the chance that all pass grows strictly with the share `s` of blind
rounds. -/
theorem allPass_strict (q : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k) (s s' : ℝ) (hss : s < s') (hq : ∀ i < k, s' ≤ q i)
    (hq1 : ∀ i < k, q i < 1) : allPass q k s < allPass q k s' := by
  sorry

/-- **The common part is unique (Section 7, the form `s + (1 − s) ρ^k`).** Suppose a share `s < 1` of rounds is blind,
and elsewhere `k ≥ 2` checks pass independently with chances `r i < 1`; or a share `s'`, with chances `r' i`. If both
give every check the same rate and all of them together the same joint rate, then `s = s'` and `r i = r' i` for every
check. -/
theorem common_part_unique (k : ℕ) (hk : 2 ≤ k) (s s' : ℝ) (r r' : ℕ → ℝ) (hs1 : s < 1) (hs1' : s' < 1)
    (hr : ∀ i < k, 0 ≤ r i ∧ r i < 1) (hr' : ∀ i < k, 0 ≤ r' i ∧ r' i < 1)
    (hrate : ∀ i < k, s + (1 - s) * r i = s' + (1 - s') * r' i)
    (hjoint : s + (1 - s) * ∏ i ∈ range k, r i = s' + (1 - s') * ∏ i ∈ range k, r' i) :
    s = s' ∧ ∀ i < k, r i = r' i := by
  sorry

/-- **Study 5 read by the form (Section 11, "The blind-round floor").** Three authorizers passed `407`, `860`, and `410`
of `1,824` plants, and all three together `100`. Read by the form, the common cause is between `0.0387` and `0.0388`,
about `4%`. -/
theorem worked_common_part (s : ℝ) (r : ℕ → ℝ) (hs1 : s < 1) (hr : ∀ i < 3, 0 ≤ r i ∧ r i < 1)
    (h0 : s + (1 - s) * r 0 = 407 / 1824) (h1 : s + (1 - s) * r 1 = 860 / 1824) (h2 : s + (1 - s) * r 2 = 410 / 1824)
    (hjoint : s + (1 - s) * (r 0 * r 1 * r 2) = 100 / 1824) : 387 / 10 ^ 4 < s ∧ s < 388 / 10 ^ 4 := by
  sorry

/-- **Two plants of one class bound the blind rounds (the program's note on study 5; Section 11, "The blind-round
floor").** `𝒮` is the state of the batch: its common cause and the class of its plants. Two plants of the class are put
in; `A` and `A'`: every authorizer passes the first, the second. Given the state each has the same chance, and the two
are independent. In a blind batch, `b`, every authorizer passes any plant. Let `q₁` be the chance that one plant passes
everywhere and `q₂` that both do. Then the chance of a blind batch is at most `q₂`; and `Pr(b) (1 − 2 q₁ + q₂) ≤ q₂ −
q₁²`, so that it is at most the excess of the joint rate over independence, divided by `1 − 2 q₁ + q₂`. -/
theorem blind_le_two_plants {𝒮 mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (h𝒮 : 𝒮 ≤ mΩ)
    (A A' b : Set Ω) (hA : MeasurableSet A) (hA' : MeasurableSet A') (hb : MeasurableSet[𝒮] b)
    (hsame : ∀ᵐ ω ∂μ, (μ⟦A'|𝒮⟧) ω = (μ⟦A|𝒮⟧) ω)
    (hindep : ∀ᵐ ω ∂μ, (μ⟦A ∩ A'|𝒮⟧) ω = (μ⟦A|𝒮⟧) ω * (μ⟦A'|𝒮⟧) ω)
    (hblind : ∀ᵐ ω ∂μ, ω ∈ b → (μ⟦A|𝒮⟧) ω = 1) :
    μ.real b ≤ μ.real (A ∩ A') ∧
      μ.real b * (1 - 2 * μ.real A + μ.real (A ∩ A')) ≤ μ.real (A ∩ A') - μ.real A ^ 2 := by
  sorry

/-- **The bound is attained by the form of Section 7.** If a share `s < 1` of batches is blind and in every other batch
a plant passes everywhere with one chance `h < 1`, so that `q₁ = s + (1 − s) h` and `q₂ = s + (1 − s) h²`, then `s` is
exactly `(q₂ − q₁²) / (1 − 2 q₁ + q₂)`. In particular `s = 0` when two plants pass together as often as independence
gives: the excess of one plant's joint rate over the seats' rates was then hard items, and not blind batches. -/
theorem two_plants_fix_blind (s h q₁ q₂ : ℝ) (hs : s < 1) (hh : h < 1) (h1 : q₁ = s + (1 - s) * h)
    (h2 : q₂ = s + (1 - s) * h ^ 2) :
    s = (q₂ - q₁ ^ 2) / (1 - 2 * q₁ + q₂) ∧ (q₂ = q₁ ^ 2 → s = 0) := by
  sorry

/-- **A reporting channel's rate, without independence (Proposition 13.2).** `C`: the regime's own checks surface the
hidden evidence in the round, with chance `m`; `H`: the channel surfaces it, with chance `r` among the rounds in which
the checks do not. Then the evidence surfaces with chance `1 − (1 − m) (1 − r)`. That the channel finds a share `r` of
what the checks have not found is all that is used of the two. -/
theorem combined_rate_cond {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (C H : Set Ω)
    (hC : MeasurableSet C) (m r : ℝ) (hm : μ.real C = m) (hr : (μ[|Cᶜ]).real H = r) :
    μ.real (C ∪ H) = 1 - (1 - m) * (1 - r) := by
  sorry

/-- **The same round by round (Proposition 13.2 in the hazard of Proposition 9.7).** Given everything that has happened,
`𝒢`, the checks surface the evidence with chance at least `m`, and the channel surfaces at least the share `r` of what
they miss. Then, given `𝒢`, it surfaces with chance at least `1 − (1 − m) (1 − r)`. -/
theorem combined_rate_past {𝒢 mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (h𝒢 : 𝒢 ≤ mΩ)
    (C H : Set Ω) (hC : MeasurableSet C) (hH : MeasurableSet H) (m r : ℝ) (hr1 : r ≤ 1) (hm : ∀ᵐ ω ∂μ, m ≤ (μ⟦C|𝒢⟧) ω)
    (hr : ∀ᵐ ω ∂μ, r * (μ⟦Cᶜ|𝒢⟧) ω ≤ (μ⟦Cᶜ ∩ H|𝒢⟧) ω) :
    ∀ᵐ ω ∂μ, 1 - (1 - m) * (1 - r) ≤ (μ⟦C ∪ H|𝒢⟧) ω := by
  sorry

end Remarks

end Veil.GuardCounts
