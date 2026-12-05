/-
veil: standby seats drawn from the eligible pool, one reserve shared by obligations, slots fixed per class
(package W19). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Panels4.lean` repeats every definition and statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
What is here: Proposition 13.15 parts 4 and 5 (the skip rule draws uniformly from the eligible pool; one filling is
dominated by draws without replacement at a floor; any sequence of appointments, with silencing and redraws, is
bounded by `C(n, j) ∏_{l<j} (A − l)/e_min`) and the worked numbers of Section 13 at the eligible pool of `32`
(and `182`), with the resampling figure `0.2279` proved the best silencing adversary's chance in a game over all
strategies; Proposition 13.16(4) (one reserve shared by obligations that meet the same outage: the condition, the
least joint reserve, at most the sum apart, equal to it on a product of outages) and its worked `16`, `10`, `16`;
Proposition 13.17(4) (slots committed before the outage serve a class exactly when they lie in every outage's set);
and Proposition 10.20(b) (the rise a joining fallback causes in a shared reserve lies between its charge before the
outage and its reserve apart; a schedule admitted with its fallback's charge keeps the ledger viable exactly when it
fits in what is free, composed with Proposition 5.3's commitment game and, through `Veil.Viability.viable_ledger`,
Theorem 5.1).
Model. The beacon's order is a uniformly random permutation of the registered pool (`Fin P`), a standby's rank being
`σ x`; appointments are a process of `Veil.Ledger` (laws given the past; a history here is listed oldest first and the
law reads it newest first, `h.reverse`), with the outcome of each appointment carrying whatever the adversary and the
beacon chose. Chances are real numbers; the hypergeometric tail is the exact rational law of draws without
replacement, defined draw by draw and checked against the closed form of release 21 (`Veil.Panels3.twoHidden`).
-/
import Veil.Ledger
import Veil.Panels3
import Veil.Viability

open scoped BigOperators NNReal

namespace Veil.Panels4

open Finset

/-! ## Proposition 13.15(4): the skip rule draws uniformly from the eligible pool -/

section Skip

variable {P : ℕ}

/-- **Proposition 13.15(4), the skip rule's draw.** With the beacon's order a uniform permutation `σ` of the `P`
registered standbys (standby `x` has rank `σ x`), the chance that the appointment takes `y`: that `y` is in the
eligible pool `E` (no seat held, every unit below its cap under every count, fixed before the beacon's output) and
comes before every other member of `E`. -/
noncomputable def skipChance (E : Finset (Fin P)) (y : Fin P) : ℝ :=
  ((univ.filter fun σ : Equiv.Perm (Fin P) => y ∈ E ∧ ∀ z ∈ E, σ y ≤ σ z).card : ℝ) /
    (Fintype.card (Equiv.Perm (Fin P)) : ℝ)

/-- **Proposition 13.15(4), a marked standby appointed.** The chance, over the beacon's uniform order, that the first
member of the eligible pool `E` is in `M`, the standbys of units the counts miss. -/
noncomputable def markedChance (E M : Finset (Fin P)) : ℝ :=
  ((univ.filter fun σ : Equiv.Perm (Fin P) => ∃ y ∈ E ∩ M, ∀ z ∈ E, σ y ≤ σ z).card : ℝ) /
    (Fintype.card (Equiv.Perm (Fin P)) : ℝ)

/-- **Proposition 13.15(4), the draw is uniform over the eligible pool.** Over a uniform order of the `P` registered
standbys, the skip rule appoints each member of the eligible pool `E` with chance `1/e`, `e = |E|`, however many
registered standbys it skips. -/
theorem skip_uniform (E : Finset (Fin P)) {y : Fin P} (hy : y ∈ E) :
    skipChance E y = 1 / (E.card : ℝ) := by
  sorry

/-- **Proposition 13.15(4), the marked share is that of the eligible pool.** The chance that the appointment brings a
marked standby is `|E ∩ M|/|E|`. -/
theorem marked_eq (E M : Finset (Fin P)) (hE : E.Nonempty) :
    markedChance E M = ((E ∩ M).card : ℝ) / (E.card : ℝ) := by
  sorry

/-- **Proposition 13.15(4).** Let at most `A` registered standbys be marked (`M`), let `H` be the standbys holding
seats, `m` the marked among them, and let the eligible pool `E` (fixed before the beacon's output) hold no standby
holding a seat. The appointment brings a marked standby with chance at most `(A − m)/e`, `e = |E|`; and exactly
`(A − m)/e` when `A` are marked and every marked standby holding no seat is eligible. Given everything before the
appointment, the pool, the marks and the seats are fixed and the beacon's order is independent of them, so this is
the conditional chance given the past. -/
theorem skip_marked_le (E M H : Finset (Fin P)) (A m : ℕ) (hEH : Disjoint E H) (hM : M.card ≤ A)
    (hm : (H ∩ M).card = m) (hE : E.Nonempty) :
    markedChance E M ≤ ((A : ℝ) - m) / (E.card : ℝ) ∧
      (M.card = A → M \ H ⊆ E → markedChance E M = ((A : ℝ) - m) / (E.card : ℝ)) := by
  sorry

end Skip

/-! ## Proposition 13.15(5a): one filling, against draws without replacement at a floor -/

section Fill

/-- **Proposition 13.15(5), the law of draws without replacement, draw by draw.** `hypTail j n a c k` is the chance
that, with `c` marked already counted, `k` more draws without replacement from `n` items of which `a` are marked bring
the count to `j` or more: each draw is marked with chance `a/n`. Where `n ≤ a` (every item left marked, or none left)
the draw is counted as marked. From a start `n = F`, `a = A ≤ F`, `c = 0` and `k ≤ F` draws, only states with `a ≤ n`
occur, and this is the hypergeometric tail `Σ_{i ≥ j} C(A, i) C(F − A, k − i)/C(F, k)`. -/
def hypTail (j : ℕ) : ℕ → ℕ → ℕ → ℕ → ℚ
  | _, _, c, 0 => if j ≤ c then 1 else 0
  | n, a, c, k + 1 =>
    if n ≤ a then hypTail j (n - 1) (a - 1) (c + 1) k
    else (a : ℚ) / n * hypTail j (n - 1) (a - 1) (c + 1) k + ((n - a : ℕ) : ℚ) / n * hypTail j (n - 1) a c k

/-- **Proposition 13.15(5), the chance of an event after `k` more appointments.** Appointments are a process `P` of
`Veil.Ledger` on outcomes `α` (each outcome carries the standby appointed and whatever the adversary chose); a history
`h` here lists the appointments oldest first, and the law reads it newest first. `seqChance P E k h` is the chance,
from `h`, that the history after `k` more appointments satisfies `E`. -/
noncomputable def seqChance {α : Type} [Fintype α] (P : Veil.Process α) (E : List α → Prop) : ℕ → List α → ℝ
  | 0, h => by classical exact if E h then 1 else 0
  | k + 1, h => ∑ x, P.law h.reverse x * seqChance P E k (h ++ [x])

/-- **Proposition 13.15(5a).** Let `s` appointments be made from no standby holding a seat, with none leaving a seat
between them, so that the marked among the first `i` all hold seats at the `(i+1)`-th; let `A` standbys at most be
marked and the `(i+1)`-th appointment's eligible pool have at least `F − i` members on every path. By part 4 the
`(i+1)`-th is then marked, given the past `h` (`i = |h|`), with chance `p(h) ≤ (A − m)/e ≤ (A − m)/(F − i)`, `m` the
marked so far: the premise `hp`, stated multiplied out so that it says nothing once `F − i` is `0`. Then the chance
that `j` or more of the `s` are marked is at most `hypTail j F A 0 s`, the chance that `j` or more of `s` draws
without replacement from `F` items, `A` of them marked, are marked. The appointments may adapt to everything before
them (the outcome type carries it), and eligibility may change within the filling. -/
theorem fill_tail_le {α : Type} [Fintype α] (P : Veil.Process α) (mark : α → Bool) (F A j s : ℕ)
    (hp : ∀ h : List α, ((F - h.length : ℕ) : ℝ) * (∑ x, if mark x then P.law h.reverse x else 0) ≤
      ((A - h.countP mark : ℕ) : ℝ)) :
    seqChance P (fun g => j ≤ g.countP mark) s [] ≤ (hypTail j F A 0 s : ℝ) := by
  sorry

/-- **Proposition 13.15(5a), the premise from part 4.** If an appointment's chance of a marked standby is at most
`(A − m)/e` (part 4, `skip_marked_le`) with an eligible pool `e ≥ F − i > 0`, then `(F − i)·p ≤ A − m`, the premise of
`fill_tail_le`. -/
theorem fill_premise (p : ℝ) (A m e Fi : ℕ) (hp0 : 0 ≤ p) (hm : m ≤ A) (he : Fi ≤ e) (he0 : 0 < e)
    (hp : p ≤ ((A : ℝ) - m) / e) : (Fi : ℝ) * p ≤ ((A - m : ℕ) : ℝ) := by
  sorry

end Fill

/-! ## Proposition 13.15(5b): any sequence of appointments, whatever is silenced -/

section Sequence

variable {α : Type} [Fintype α]

/-- **Proposition 13.15(5b), the marked standbys holding seats.** `held h` is the set of appointments (counted from
`0`, oldest first) whose standbys hold seats after the history `h`; the marked among them are counted. -/
def markedHeld (mark : α → Bool) (held : List α → Finset ℕ) (h : List α) : ℕ :=
  ((held h).filter fun i => (h[i]?).any mark).card

/-- **Proposition 13.15(5b), the event.** At some moment of the history `h` (after its first `t` appointments, with
whatever left seats by then), `j` or more marked standbys hold seats at once. -/
def EverAtOnce (mark : α → Bool) (held : List α → Finset ℕ) (j : ℕ) (h : List α) : Prop :=
  ∃ t ≤ h.length, j ≤ markedHeld mark held (h.take t)

/-- **Proposition 13.15(5b).** Over any `n` appointments of a process `P` (each outcome carrying the standby appointed
and whatever the adversary chose, silencing included), with `held` the appointments whose standbys hold seats after
a history (a standby holds its seat from its appointment until it leaves: `hheld_lt`, `hheld_prefix`), let each
appointment's eligible pool `e h` have at least `e_min > 0` members, and, by part 4, let it bring a marked standby with
chance at most `(A − m)/e`, `m` the marked holding seats. Then the chance that at some moment `j` or more marked
standbys hold seats at once is at most `C(n, j) ∏_{l<j} (A − l)/e_min`, whatever standbys leave seats between the
appointments and whoever silences them. -/
theorem sequence_union_bound (P : Veil.Process α) (mark : α → Bool) (held : List α → Finset ℕ)
    (hheld_lt : ∀ h i, i ∈ held h → i < h.length)
    (hheld_prefix : ∀ g k i, i ∈ held g → i < k → k ≤ g.length → i ∈ held (g.take k))
    (e : List α → ℕ) (A emin n j : ℕ) (hemin : 0 < emin) (he : ∀ h, emin ≤ e h)
    (hp : ∀ h, (∑ x, if mark x then P.law h.reverse x else 0) ≤ ((A - markedHeld mark held h : ℕ) : ℝ) / e h) :
    seqChance P (EverAtOnce mark held j) n [] ≤ (n.choose j : ℝ) * ∏ l ∈ range j, ((A - l : ℕ) : ℝ) / emin := by
  sorry

end Sequence

/-! ## Proposition 13.15: the worked numbers at the eligible pool -/

section Worked

/-- **Section 13's resampling adversary, as `examples/standby_pool.py` part D computes it.** `resampleV j r̄ n pm pu hm
hu` is the dynamic program's value with `n` appointments left, `pm` marked and `pu` unmarked standbys eligible,
`hm` marked and `hu` unmarked holding seats, at most `r̄` holding at once: before each appointment the adversary,
knowing the marks, silences any holders (who leave and are not returned), then the beacon draws uniformly from the
eligible; the value is the largest chance of `j` or more marked holding at once. That it is the best adversary's
chance is `resample_optimal`: no strategy does better (`stratVal`), and one attains it. -/
def resampleV (j rbar : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, _, _, hm, _ => if j ≤ hm then 1 else 0
  | left + 1, pm, pu, hm, hu =>
    if j ≤ hm then 1 else
    ((List.range (hm + 1)).flatMap fun dm => (List.range (hu + 1)).map fun du => (hm - dm, hu - du)).foldl
      (fun best q => if rbar ≤ q.1 + q.2 ∨ pm + pu = 0 then best else
        max best ((pm : ℚ) / (pm + pu) * resampleV j rbar left (pm - 1) pu (q.1 + 1) q.2 +
          (pu : ℚ) / (pm + pu) * resampleV j rbar left pm (pu - 1) q.1 (q.2 + 1))) 0

set_option maxRecDepth 100000 in
/-- **Proposition 13.15, the worked numbers at the eligible pool** (`examples/relief_deadline.py`,
`examples/standby_pool.py`). With `5` standbys of one unit the counts miss: two at once from all `50` registered,
`2/245`; from `20` eligible holding all five, `1/19`; from the `32` eligible of the example (the caps skip the `18`
standbys of the six capped units), two at once `5/248`, five at once `1028/6293`, fourteen `1339/1798`; with a pool of
`200`, `182` eligible, two at once `10/16471` and fourteen `139033/2883511`. Each equals the closed form
`1 − (C(e − 5, r) + 5·C(e − 5, r − 1))/C(e, r)` of release 21 (`Veil.Panels3.twoHidden`). -/
theorem worked_standby_eligible :
    hypTail 2 50 5 0 2 = 2 / 245 ∧ hypTail 2 20 5 0 2 = 1 / 19 ∧ hypTail 2 32 5 0 2 = 5 / 248 ∧
    hypTail 2 32 5 0 5 = 1028 / 6293 ∧ hypTail 2 32 5 0 14 = 1339 / 1798 ∧
    hypTail 2 182 5 0 2 = 10 / 16471 ∧ hypTail 2 182 5 0 14 = 139033 / 2883511 ∧
    Veil.Panels3.twoHidden 50 2 = 2 / 245 ∧ Veil.Panels3.twoHidden 20 2 = 1 / 19 ∧
    Veil.Panels3.twoHidden 32 2 = 5 / 248 ∧ Veil.Panels3.twoHidden 32 5 = 1028 / 6293 ∧
    Veil.Panels3.twoHidden 32 14 = 1339 / 1798 ∧ Veil.Panels3.twoHidden 182 2 = 10 / 16471 ∧
    Veil.Panels3.twoHidden 182 14 = 139033 / 2883511 := by
  sorry

/-- **Proposition 13.15, the printed digits.** `5/248 = 0.0202`, `2/245 = 0.0082`, `1028/6293 = 0.1634`,
`1339/1798 = 0.7447`, `10/16471 = 0.0006`, `139033/2883511 = 0.0482`, each to the four places printed. -/
theorem worked_standby_digits :
    ((0.02015 : ℚ) ≤ 5 / 248 ∧ (5 / 248 : ℚ) < 0.02025) ∧ ((0.00815 : ℚ) ≤ 2 / 245 ∧ (2 / 245 : ℚ) < 0.00825) ∧
    ((0.16335 : ℚ) ≤ 1028 / 6293 ∧ (1028 / 6293 : ℚ) < 0.16345) ∧
    ((0.74465 : ℚ) ≤ 1339 / 1798 ∧ (1339 / 1798 : ℚ) < 0.74475) ∧
    ((0.00055 : ℚ) ≤ 10 / 16471 ∧ (10 / 16471 : ℚ) < 0.00065) ∧
    ((0.04815 : ℚ) ≤ 139033 / 2883511 ∧ (139033 / 2883511 : ℚ) < 0.04825) := by
  sorry

set_option maxRecDepth 100000 in
/-- **Section 13's resampling figure and part 5(b)'s bound.** Among `32` eligible, `5` marked, at most two holding at
once, the dynamic program gives `5737/25172 = 0.2279` over six appointments and `5/248` over two (one filling); part
5(b) at `n = 6`, `j = 2`, `A = 5` and `e_min = 32 − 6 + 1 = 27` (silenced standbys are not returned to the pool) gives
`C(6, 2)·(5/27)(4/27) = 100/243 = 0.4115`, above the dynamic program's value. -/
theorem worked_resample :
    resampleV 2 2 6 5 27 0 0 = 5737 / 25172 ∧ resampleV 2 2 2 5 27 0 0 = 5 / 248 ∧
    ((0.22785 : ℚ) ≤ 5737 / 25172 ∧ (5737 / 25172 : ℚ) < 0.22795) ∧
    ((Nat.choose 6 2 : ℝ) * ∏ l ∈ range 2, ((5 - l : ℕ) : ℝ) / 27 = 100 / 243) ∧
    ((0.41145 : ℝ) ≤ 100 / 243 ∧ (100 / 243 : ℝ) < 0.41155) ∧ ((5737 / 25172 : ℝ) ≤ 100 / 243) := by
  sorry

set_option maxRecDepth 100000 in
/-- **The least eligible pool for two at once within `1/1000`** (`examples/relief_deadline.py`). With five marked, two
at once are both marked with chance at most `1/1000` from an eligible pool of `142`, and above it from every pool of
`5` to `141`. -/
theorem least_eligible_pool :
    hypTail 2 142 5 0 2 ≤ 1 / 1000 ∧ ∀ e ∈ Finset.Icc 5 141, 1 / 1000 < hypTail 2 e 5 0 2 := by
  sorry

/-- **The resampling game, played by a strategy.** The adversary knows the marks and, before each appointment, picks
the holders to keep, `st h left pm pu hm hu = (hm', hu')` with `hm' ≤ hm` and `hu' ≤ hu` (the others are silenced,
leave and are not returned), from the history `h` of the beacon's draws (`true` for a marked standby) and the state;
the beacon then draws uniformly from the `pm + pu` eligible, and the drawn standby holds a seat. At most `r̄` hold at
once: an appointment is made only if fewer than `r̄` are kept and someone is eligible; a choice outside these rules
ends the game (it brings no appointment, so it is never better than a lawful one). `stratVal` is the chance, under
the strategy, that `j` or more marked standbys hold seats at once within `n` appointments. -/
def stratVal (j rbar : ℕ) (st : List Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → List Bool → ℚ
  | 0, _, _, hm, _, _ => if j ≤ hm then 1 else 0
  | left + 1, pm, pu, hm, hu, h =>
    if j ≤ hm then 1 else
    if (st h (left + 1) pm pu hm hu).1 ≤ hm ∧ (st h (left + 1) pm pu hm hu).2 ≤ hu ∧
        ¬ (rbar ≤ (st h (left + 1) pm pu hm hu).1 + (st h (left + 1) pm pu hm hu).2 ∨ pm + pu = 0) then
      (pm : ℚ) / (pm + pu) * stratVal j rbar st left (pm - 1) pu ((st h (left + 1) pm pu hm hu).1 + 1)
          (st h (left + 1) pm pu hm hu).2 (h ++ [true]) +
        (pu : ℚ) / (pm + pu) * stratVal j rbar st left pm (pu - 1) (st h (left + 1) pm pu hm hu).1
          ((st h (left + 1) pm pu hm hu).2 + 1) (h ++ [false])
    else 0

/-- **The dynamic program is the best adversary's chance.** For every number of appointments and every state, no
strategy of the resampling game (`stratVal`) reaches `j` marked at once with a larger chance than `resampleV`, and some
strategy attains it, whatever the history. -/
theorem resample_optimal (j rbar n pm pu hm hu : ℕ) :
    (∀ st h, stratVal j rbar st n pm pu hm hu h ≤ resampleV j rbar n pm pu hm hu) ∧
      ∃ st : List Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ, ∀ h,
        stratVal j rbar st n pm pu hm hu h = resampleV j rbar n pm pu hm hu := by
  sorry

set_option maxRecDepth 100000 in
/-- **Section 13's `0.2279` is the best silencing adversary's chance.** Among `32` eligible standbys, `5` marked, with
at most two holding at once, no strategy brings two marked to hold seats at once within six appointments with chance
above `5737/25172`, and some strategy attains it. -/
theorem worked_resample_optimal :
    (∀ st h, stratVal 2 2 st 6 5 27 0 0 h ≤ 5737 / 25172) ∧
      ∃ st : List Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ, stratVal 2 2 st 6 5 27 0 0 [] = 5737 / 25172 := by
  sorry

end Worked

/-! ## Proposition 13.16(4): one reserve shared by obligations that meet the same outage -/

section Joint

variable {ι σ β ρ : Type*} [Fintype ι]

/-- **Proposition 13.16(4), one reserve kept.** Obligations `i ∈ ι` share the admitted set of outages `σ`, one outage
for all of them; obligation `i` sees the class `obs i s` of the outage when it must choose, has its charge `c i` before
the outage is known and the charge `v i j s` of route `j` in outage `s`; `eligJ` says when a choice of one route for
each obligation can run and meet its deadlines in `s`, together. The rules `rules i` (one route for each class of
obligation `i`) keep every admitted outage within the reserve `R`, held once and debited by each route as it runs,
when in every outage their choice is eligible and the charges, with the `c i`, sum to at most `R`. -/
def JointKeeps (R : ℝ) (c : ι → ℝ) (obs : ι → σ → β) (eligJ : (ι → ρ) → σ → Prop) (v : ι → ρ → σ → ℝ)
    (rules : ι → β → ρ) : Prop :=
  ∀ s, eligJ (fun i => rules i (obs i s)) s ∧ ∑ i, c i + ∑ i, v i (rules i (obs i s)) s ≤ R

/-- **Proposition 13.16(4), the condition.** Rules keep every admitted outage within `R` exactly when their choice is
eligible in every outage and `R ≥ Σ_i c_i + max_{s ∈ S} Σ_i v_{i ρ_i(B_i(s))}(s)`. -/
theorem joint_keeps_iff [Fintype σ] [Nonempty σ] (R : ℝ) (c : ι → ℝ) (obs : ι → σ → β)
    (eligJ : (ι → ρ) → σ → Prop) (v : ι → ρ → σ → ℝ) (rules : ι → β → ρ) :
    JointKeeps R c obs eligJ v rules ↔ (∀ s, eligJ (fun i => rules i (obs i s)) s) ∧
      ∑ i, c i + univ.sup' univ_nonempty (fun s => ∑ i, v i (rules i (obs i s)) s) ≤ R := by
  sorry

/-- **Proposition 13.16(4), the least joint reserve exists.** With finitely many outages, classes and routes, if some
rules make an eligible choice in every outage, there is a least reserve `R₀` (namely `Σ_i c_i + min_ρ max_s Σ_i v`)
such that rules keep every admitted outage within `R` exactly when `R ≥ R₀`. -/
theorem joint_least_exists [Fintype σ] [Nonempty σ] [Fintype β] [Fintype ρ] [DecidableEq ι] [DecidableEq β]
    (c : ι → ℝ) (obs : ι → σ → β) (eligJ : (ι → ρ) → σ → Prop) (v : ι → ρ → σ → ℝ)
    (helig : ∃ rules : ι → β → ρ, ∀ s, eligJ (fun i => rules i (obs i s)) s) :
    ∃ R₀ : ℝ, ∀ R, (∃ rules, JointKeeps R c obs eligJ v rules) ↔ R₀ ≤ R := by
  sorry

/-- **Proposition 13.16(4), at most the sum apart.** Where routes eligible apart are eligible together (`hcomp`), if
each obligation alone keeps the reserve `R i` (part 1, `Veil.Panels3.fallback_reserve_iff`: some rule on its own
classes whose route is eligible and whose charge with `c i` is at most `R i` in every outage), the rules least apart
keep the shared reserve `Σ_i R i`: the least joint reserve is at most the sum of the least reserves apart. -/
theorem joint_le_sum_apart (c : ι → ℝ) (obs : ι → σ → β) (eligJ : (ι → ρ) → σ → Prop) (v : ι → ρ → σ → ℝ)
    (eligI : ι → ρ → σ → Prop) (hcomp : ∀ s (ch : ι → ρ), (∀ i, eligI i (ch i) s) → eligJ ch s) (R : ι → ℝ)
    (hR : ∀ i, ∃ r : β → ρ, ∀ s, eligI i (r (obs i s)) s ∧ c i + v i (r (obs i s)) s ≤ R i) :
    ∃ rules, JointKeeps (∑ i, R i) c obs eligJ v rules := by
  sorry

/-- **Proposition 13.16(4), equal to the sum on a product.** Let the outages be a product, `s : ι → τ` with obligation
`i` meeting `s i`, its classes `o i`, eligibility `e i` and charges `w i` depending on its own coordinate alone, and a
choice eligible together exactly when each route is eligible for its own obligation. Then rules keep the shared
reserve `R` exactly when there are reserves `R i`, each kept by obligation `i` alone, with `Σ_i R i ≤ R`: the least
joint reserve is the sum of the least reserves apart. -/
theorem joint_product_iff {τ : Type*} [Fintype τ] [Nonempty τ] [DecidableEq ι] (R : ℝ) (c : ι → ℝ)
    (o : ι → τ → β) (e : ι → ρ → τ → Prop) (w : ι → ρ → τ → ℝ) :
    (∃ rules, JointKeeps R c (fun i (s : ι → τ) => o i (s i)) (fun ch s => ∀ i, e i (ch i) (s i))
        (fun i j s => w i j (s i)) rules) ↔
      ∃ Ri : ι → ℝ, (∀ i, ∃ r : β → ρ, ∀ t, e i (r (o i t)) t ∧ c i + w i (r (o i t)) t ≤ Ri i) ∧
        ∑ i, Ri i ≤ R := by
  sorry

/-- **Proposition 10.20(b), the rise a joining fallback causes, from above.** Obligations `ι` already share a reserve
and the schedule's obligations `κ` join it. Where routes eligible for each group are eligible together, if the
earlier ones keep `R₀` and the new ones alone keep `R₁`, all of them keep `R₀ + R₁`: the rise in the least joint
reserve is at most the joining obligations' own least reserve. -/
theorem joint_rise_le {κ : Type*} [Fintype κ] (c : ι ⊕ κ → ℝ) (obs : ι ⊕ κ → σ → β)
    (eligJ : (ι ⊕ κ → ρ) → σ → Prop) (v : ι ⊕ κ → ρ → σ → ℝ) (eligO : (ι → ρ) → σ → Prop)
    (eligN : (κ → ρ) → σ → Prop)
    (hcomp : ∀ s (ch : ι ⊕ κ → ρ), eligO (fun i => ch (Sum.inl i)) s → eligN (fun k => ch (Sum.inr k)) s →
      eligJ ch s)
    (R₀ R₁ : ℝ) (rO : ι → β → ρ) (rN : κ → β → ρ)
    (hO : JointKeeps R₀ (fun i => c (Sum.inl i)) (fun i => obs (Sum.inl i)) eligO (fun i => v (Sum.inl i)) rO)
    (hN : JointKeeps R₁ (fun k => c (Sum.inr k)) (fun k => obs (Sum.inr k)) eligN (fun k => v (Sum.inr k)) rN) :
    JointKeeps (R₀ + R₁) c obs eligJ v (Sum.elim rO rN) := by
  sorry

/-- **Proposition 10.20(b), the rise from below.** Where a choice that runs together runs for the earlier obligations
alone (`hres`) and charges are nonnegative, if all of them keep `R`, the earlier ones keep `R − Σ_k c_k`: the rise is
at least what the joining obligations charge before the outage is known. -/
theorem joint_rise_ge {κ : Type*} [Fintype κ] (c : ι ⊕ κ → ℝ) (obs : ι ⊕ κ → σ → β)
    (eligJ : (ι ⊕ κ → ρ) → σ → Prop) (v : ι ⊕ κ → ρ → σ → ℝ) (eligO : (ι → ρ) → σ → Prop)
    (hres : ∀ s (ch : ι ⊕ κ → ρ), eligJ ch s → eligO (fun i => ch (Sum.inl i)) s)
    (hv : ∀ k j s, 0 ≤ v (Sum.inr k) j s) (R : ℝ) (rules : ι ⊕ κ → β → ρ)
    (h : JointKeeps R c obs eligJ v rules) :
    JointKeeps (R - ∑ k, c (Sum.inr k)) (fun i => c (Sum.inl i)) (fun i => obs (Sum.inl i)) eligO
      (fun i => v (Sum.inl i)) (fun i => rules (Sum.inl i)) := by
  sorry

/-- **Proposition 13.16(4), the worked numbers** (`examples/joint_reserve.py`). Two obligations with `c_i = 0` and one
route each, charging `(2, 8)` and `(8, 2)` in two outages (`Veil.Panels3.exV2`): each needs `8` apart (`8` kept, `7`
not), `16` in all; one reserve held for both when they meet the same outage needs `10` (`10` kept, `9` not); when
each may meet a different outage during the promise (the product of the two), `16` again (`16` kept, `15` not). -/
theorem worked_joint_reserve :
    (∀ i : Fin 2, (∀ s, Veil.Panels3.exV2 i s ≤ 8) ∧ ¬ ∀ s, Veil.Panels3.exV2 i s ≤ 7) ∧
    JointKeeps (ρ := Unit) 10 (fun _ : Fin 2 => 0) (fun _ (_ : Fin 2) => ()) (fun _ _ => True)
      (fun i _ s => Veil.Panels3.exV2 i s) (fun _ _ => ()) ∧
    ¬ JointKeeps (ρ := Unit) 9 (fun _ : Fin 2 => 0) (fun _ (_ : Fin 2) => ()) (fun _ _ => True)
      (fun i _ s => Veil.Panels3.exV2 i s) (fun _ _ => ()) ∧
    JointKeeps (ρ := Unit) 16 (fun _ : Fin 2 => 0) (fun _ (_ : Fin 2 → Fin 2) => ()) (fun _ _ => True)
      (fun i _ s => Veil.Panels3.exV2 i (s i)) (fun _ _ => ()) ∧
    ¬ JointKeeps (ρ := Unit) 15 (fun _ : Fin 2 => 0) (fun _ (_ : Fin 2 → Fin 2) => ()) (fun _ _ => True)
      (fun i _ s => Veil.Panels3.exV2 i (s i)) (fun _ _ => ()) := by
  sorry

/-- **Proposition 10.20(b), admission with the fallback's charge (Proposition 5.3's commitment game,
`Veil.Viability.commitGame`).** The world state `r` lists what the decisions and reservations already admitted carry
in each coming round; the schedule carries its plans' certified hazards `d` (its reach `Σ_t C(e^S_t)` is `d.sum`)
and its fallback's charge `ΔR`, the reserve `R` of Proposition 13.16 or, where the fallback joins a shared reserve,
the rise it causes in their least joint reserve (`joint_rise_le`, `joint_rise_ge`). Listed in the admitted schedule
`d'` at whatever rounds, and charged in full (`d'.sum = d.sum + ΔR`), with the pause on every menu, the admission
passes the round's spend premise and leaves the ledger state viable (the allowance never overdrawn, on every path)
exactly when `r.sum + Σ_t C(e^S_t) + ΔR ≤ ℓ`: when the schedule and its charge fit in what is free of earlier
reservations. -/
theorem schedule_joint_admit (menu : List ℝ≥0 → Finset (List ℝ≥0)) (hpause : ∀ r, ([] : List ℝ≥0) ∈ menu r)
    (r d d' : List ℝ≥0) (ℓ ΔR : ℝ≥0) (hd' : d'.sum = d.sum + ΔR) :
    ((Veil.Viability.commitGame menu).hazard r d' ≤ ℓ ∧
      ∀ r' ∈ (Veil.Viability.commitGame menu).next r d',
        Veil.Viability.Viable (Veil.Viability.commitGame menu) r' (ℓ - (Veil.Viability.commitGame menu).hazard r d')) ↔
    r.sum + d.sum + ΔR ≤ ℓ := by
  sorry

/-- **Proposition 10.20(b), the bound of Theorem 5.1 left as it was.** Run the commitment game along a process: at
each history the world state `st h` is what is outstanding, the action `act h` is a schedule from the menu admitted
only when it fits (`(st h).sum + (act h).sum` within the allowance left, as `schedule_joint_admit` requires; the pause
always fits), and the next state is what both carry afterwards. If the start's outstanding reach fits in `ℓ₀` and each
round's certified hazard covers the chance of a harm in it where the certificate holds (Theorem 5.1's cover premise),
the chance of a harm within `T` rounds is at most the chance that the certificate fails within them plus `ℓ₀`
(`Veil.Viability.viable_ledger`). -/
theorem schedule_joint_ledger {α : Type} [Fintype α] (menu : List ℝ≥0 → Finset (List ℝ≥0))
    (hpause : ∀ r, ([] : List ℝ≥0) ∈ menu r) (P : Veil.Process α) (harm : List α → α → Bool)
    (cert : List α → Bool) (st act : List α → List ℝ≥0) (ℓ₀ : ℝ≥0)
    (hcover : ∀ h, Veil.Reach P h → cert h = true →
      Veil.harmNext P harm h ≤ (Veil.Viability.commitGame menu).hazard (st h) (act h))
    (hnext : ∀ h x, Veil.Reach P (x :: h) → cert (x :: h) = true →
      st (x :: h) = (Veil.Viability.addSched (st h) (act h)).tail)
    (htest : ∀ h, (st h).sum + (act h).sum ≤ Veil.Viability.gameLedger (Veil.Viability.commitGame menu) st act ℓ₀ h)
    (hstart : (st []).sum ≤ ℓ₀) (hcert : cert [] = true) (T : ℕ) :
    Veil.harmWithin P harm T [] ≤ Veil.failWithin P cert T [] + ℓ₀ := by
  sorry

end Joint

/-! ## Proposition 13.17(4): slots committed before the outage shows itself -/

section Slots

/-- **Proposition 13.17(4).** Let the slots that can serve obligation `i` depend on the outage, `E i s`, and let slots
be committed before the outage shows itself. One assignment (injective: each obligation its own slot) serves every
outage of a class `B` the rule cannot yet tell apart exactly when it is an assignment for the sets
`⋂_{s ∈ B} E i s`; so part 1 (Hall's condition, `Veil.Panels3.slots_assignable_iff`) applies to those sets, class by
class: such an assignment exists exactly when every set `R` of obligations has at least `|R|` slots in
`⋃_{i ∈ R} ⋂_{s ∈ B} E i s`. Obligations sharing a reserve are matched together by taking `ι` to be all of them. -/
theorem class_slots_iff {ι σ α : Type*} [Fintype α] [DecidableEq α] (E : ι → σ → Finset α) (B : Finset σ) :
    ((∃ f : ι → α, Function.Injective f ∧ ∀ s ∈ B, ∀ i, f i ∈ E i s) ↔
      ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ B.inf (E i)) ∧
    ((∃ f : ι → α, Function.Injective f ∧ ∀ s ∈ B, ∀ i, f i ∈ E i s) ↔
      ∀ R : Finset ι, R.card ≤ (R.biUnion fun i => B.inf (E i)).card) := by
  sorry

end Slots

end Veil.Panels4
