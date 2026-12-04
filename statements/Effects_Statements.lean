/-
veil: Sections 5, 13 and 14: claims on effects, records, seats and service. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Effects.lean` repeats every definition and statement word for word.
Built against mathlib v4.36.0 and the modules `Veil.Ledger`, `Veil.Gate`, `Veil.TopSum`, `Veil.Bottleneck` and
`Veil.Viability`.
Contents. Section 5: Corollary 5.1 on the bottleneck's information (its first form; `Veil.Measured` states the second);
cover averaged over what the bottleneck cannot see; the charge for removal's lives; switching between stable rules; the
plan's worst case as an allowance; the reservation numbers. Section 13: what the record omits; requalification on a
calendar; no least reservation; rights that pass only downward; marks that follow routes; a captured layer; Proposition
13.5 (what a change of control carries); seats rebuilt before they fail; the worked numbers of offers, succession and
the bottleneck's counts. Section 14: a reporting channel's rate; the steps of the escape bound; Proposition 14.5 (check
and effect in one step); the worked numbers of order of service and of the defenses. The blind read changed one
statement: `rebuilt_seat_le` gains the premise `0 ≤ p`, without which it is false.
-/
import Veil.Viability
import Veil.Gate
import Veil.TopSum

open scoped BigOperators ENNReal NNReal

noncomputable section

open Classical

namespace Veil.Effects

open Veil.Viability

/-! ## Section 5 -/

/-- The chance of the history `h` under `P` (newest outcome first, as in `Veil.harmWithin`): the product of the law
along it. -/
def pathWeight {α : Type} [Fintype α] (P : Process α) : List α → ℝ
  | [] => 1
  | x :: h => pathWeight P h * P.law h x

/-- `fiberSum obs f hy`: the sum of `f` over the world's histories whose observed history is `hy`, when the
bottleneck sees `obs x` of each outcome `x`. -/
def fiberSum {α β : Type} [Fintype α] (obs : α → β) : (List α → ℝ) → List β → ℝ
  | f, [] => f []
  | f, y :: hy => fiberSum obs (fun hx => ∑ x ∈ Finset.univ.filter (fun x => obs x = y), f (x :: hx)) hy

/-- **Corollary 5.1 (the ledger on the bottleneck's information).** The world runs the process `P` on finitely many
outcomes, and the bottleneck sees `obs x` of each outcome `x`, finitely many values that include whether the round
brought a severe harm and whether the certificates still hold; so harm (`harmY`) and the certificate event (`GY`)
are functions of what it sees. Let the allotments `a` be functions of the observed history. Suppose that at every
observed history of positive chance at which the certificates hold, the chance of a harm in the next round given that
history is at most its allotment (written without division: the chance of the history and a harm next is at most `a`
times the chance of the history), and spend holds there. Then the conclusion of Theorem 1 holds for the world: the
chance of a harm within `T` rounds is at most the chance that the certificates fail within them plus `L₀`. -/
theorem ledger_observed {α β : Type} [Fintype α] [Fintype β] (P : Process α) (obs : α → β)
    (harmY : List β → β → Bool) (GY : List β → Bool) (L₀ : ℝ) (a : List β → ℝ)
    (hcover : ∀ hy, 0 < fiberSum obs (pathWeight P) hy → GY hy = true →
      fiberSum obs (fun hx => pathWeight P hx * harmNext P (fun h x => harmY (h.map obs) (obs x)) hx) hy ≤
        a hy * fiberSum obs (pathWeight P) hy)
    (hspend : ∀ hy, 0 < fiberSum obs (pathWeight P) hy → GY hy = true → a hy ≤ remaining L₀ a hy)
    (hG : GY [] = true) (T : ℕ) :
    harmWithin P (fun h x => harmY (h.map obs) (obs x)) T [] ≤
      failWithin P (fun h => GY (h.map obs)) T [] + L₀ := by
  sorry

/-- **Cover read through the bottleneck's eyes (Section 5, after Corollary 5.1).** Let the states that the bottleneck
cannot tell apart, given what it has seen, have chances `w k ≥ 0`, and in state `k` let premise (H) hold: the chance
of a harm through the bottleneck is at most `γ·Top_m(e)·ι k + Σ_p u k p·e p`, with the exposures `e`, the bottleneck's
own choice, the same in every state. Then the chance of a harm given what it has seen is at most `γ·Top_m(e)` times
the escape chance averaged over those states, plus `Σ_p ū_p·e_p` with each hazard averaged the same way. -/
theorem cover_averaged {κ ρ : Type} [Fintype κ] [Fintype ρ] (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (γ : ℝ) (m : ℕ)
    (e : ρ → ℝ) (esc : κ → ℝ) (u : κ → ρ → ℝ) (harm : κ → ℝ)
    (hH : ∀ k, harm k ≤ γ * topSum m e * esc k + ∑ p, u k p * e p) :
    ∑ k, w k * harm k ≤ γ * topSum m e * (∑ k, w k * esc k) + ∑ p, (∑ k, w k * u k p) * e p := by
  sorry

/-- The largest of `b 0, …, b t`. -/
def runMax (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => b 0
  | t + 1 => max (runMax b t) (b (t + 1))

/-- What removal's deliberate term has been debited by round `t` (Section 5, "The allotments are adaptive"), with
`ℓ t` the lives the adversary can still lose in round `t` and `b t` the bound `η/(η + κ)` in force then. Round `0`
debits every life at `b 0`; each later round debits the remaining lives again for the rise of the bound above the
largest value already charged, and nothing when the bound falls or returns to a value already charged. -/
def lifeCharge (ℓ b : ℕ → ℝ) : ℕ → ℝ
  | 0 => ℓ 0 * b 0
  | t + 1 => lifeCharge ℓ b t + ℓ (t + 1) * (runMax b (t + 1) - runMax b t)

/-- **Each life is charged the largest bound it lived under (Section 5).** The charge for removal by round `t` is
the remaining lives at the largest bound so far, plus, for every round `s < t`, the lives lost after it
(`ℓ s − ℓ (s + 1)`) at the largest bound up to `s`. -/
theorem lifeCharge_eq (ℓ b : ℕ → ℝ) (t : ℕ) :
    lifeCharge ℓ b t = ℓ t * runMax b t + ∑ s ∈ Finset.range t, (ℓ s - ℓ (s + 1)) * runMax b s := by
  sorry

/-- **A fall is never credited back (Section 5).** With the lives counted nonnegative, the charge for removal never
falls, whatever the bound does. -/
theorem lifeCharge_mono (ℓ b : ℕ → ℝ) (hℓ : ∀ t, 0 ≤ ℓ t) : Monotone (lifeCharge ℓ b) := by
  sorry

/-- **The ledger needs no stability (Section 5).** The matrices with rows `(0, 2), (0, 0)` and `(0, 0), (2, 0)` each
have spectral radius `0` (their spectrum is `{0}`), and their product has the eigenvalue `4`. -/
theorem switching_unstable :
    spectrum ℂ !![(0 : ℂ), 2; 0, 0] = {0} ∧ spectrum ℂ !![(0 : ℂ), 0; 2, 0] = {0} ∧
      (4 : ℂ) ∈ spectrum ℂ (!![(0 : ℂ), 2; 0, 0] * !![(0 : ℂ), 0; 2, 0]) := by
  sorry

/-- The game in which the plan in force chooses: at each state only the plan's action `af w` is eligible. -/
def planGame {W A : Type} (G : LedgerGame W A) (af : W → A) : LedgerGame W A where
  acts w := {af w}
  next := G.next
  hazard := G.hazard

/-- `p` is a path that following the plan admits from `w`. -/
def PlanPath {W A : Type} (G : LedgerGame W A) (af : W → A) (w : W) (p : ℕ → W) : Prop :=
  p 0 = w ∧ ∀ t, p (t + 1) ∈ G.next (p t) (af (p t))

/-- `V_f(w)` (Section 5, "A change judged by what it leaves"): the largest total of the round's hazards over all
rounds from `w` on, along the paths that following the plan admits. -/
def planAllowance {W A : Type} (G : LedgerGame W A) (af : W → A) (w : W) : ℝ≥0∞ :=
  ⨆ (p : ℕ → W) (_ : PlanPath G af w p), ∑' t, (G.hazard (p t) (af (p t)) : ℝ≥0∞)

/-- **The plan's worst case is a worst-case allowance (Section 5, before Proposition 5.3).** If the plan's action is
eligible at every state and admits at least one next state, `V_f` is a worst-case allowance in the sense of
Proposition 5.2 (`Veil.Viability.IsWorstAllowance`), and it equals `sup_n V_n` of the game in which the plan
chooses, the least such allowance for the choices the plan makes. -/
theorem plan_allowance_worst {W A : Type} (G : LedgerGame W A) (af : W → A) (haf : ∀ w, af w ∈ G.acts w)
    (hne : ∀ w, (G.next w (af w)).Nonempty) :
    IsWorstAllowance G (planAllowance G af) ∧ ∀ w, planAllowance G af w = ⨆ n, need (planGame G af) n w := by
  sorry

/-- **Finite where the plan keeps the ledger viable (Section 5, before Proposition 5.3).** If the plan's action
admits at least one next state everywhere, following the plan keeps `(w, ℓ)` viable exactly when `V_f(w) ≤ ℓ`. -/
theorem plan_viable_iff {W A : Type} (G : LedgerGame W A) (af : W → A) (hne : ∀ w, (G.next w (af w)).Nonempty)
    (w : W) (ℓ : ℝ≥0) : Viable (planGame G af) w ℓ ↔ planAllowance G af w ≤ (ℓ : ℝ≥0∞) := by
  sorry

/-- **Reservations and margins, worked (Section 5).** A decision of ten rounds reserved at `9·10⁻⁶` a round carries
half as much again as was reserved if the bound doubles after five rounds; and a fixed margin of `10⁻⁶` a step
against the allowance `9/1000` passes at most `9,000` steps (`fixed_margin_count`). -/
theorem worked_reservation :
    (5 * (9 / 10 ^ 6) + 5 * (2 * (9 / 10 ^ 6)) : ℝ) = 3 / 2 * (10 * (9 / 10 ^ 6)) ∧
      (9 / 1000 : ℝ) / (1 / 10 ^ 6) = 9000 := by
  sorry

/-! ## Section 13 -/

/-- **What the record omits (Section 13, "The registry").** A successor that misses an outstanding reservation reads
the outstanding total as `o' < o`; if `o' ≤ L`, some reach `y ≥ 0` fits its record, `o' + y ≤ L`, and not the
ledger, `L < o + y` (by `Veil.Viability.commit_viable_iff`, the ledger is then not viable). -/
theorem omitted_reservation (L o o' : ℝ) (ho : o' < o) (hL : o' ≤ L) :
    ∃ y : ℝ, 0 ≤ y ∧ o' + y ≤ L ∧ L < o + y := by
  sorry

/-- **Qualifications on a calendar (Section 13, "The registry").** With a qualification at every round congruent to
`φ` modulo `P`, any `W` consecutive rounds from `o` hold at least `⌊W/P⌋` of them (for `P = 0`, `⌊W/0⌋ = 0` in Lean,
so the statement asks nothing there). -/
theorem qualifications_in_window (P W o φ : ℕ) :
    W / P ≤ ((Finset.Ico o (o + W)).filter (fun t => t % P = φ % P)).card := by
  sorry

/-- **Requalification, worked (Section 13).** A qualification every `50` rounds that finds a rise with chance
`d_q = 1/2` leaves it unseen `200` rounds after it began with chance at most `(1 − 1/2)^4 = 1/16`. -/
theorem worked_requalify : (200 / 50 : ℕ) = 4 ∧ (1 - (1 / 2 : ℝ)) ^ (200 / 50 : ℕ) = 1 / 16 := by
  sorry

/-- **No least reservation, no bound (Section 13, after Proposition 13.2).** With actions in parallel and no least
reservation, a budget `B > 0` bounds nothing: for every total `X` and cost `c > 0`, some number of actions, each
reserving a positive amount and together at most `B`, cost at least `X`. -/
theorem no_least_reservation (B c X : ℝ) (hB : 0 < B) (hc : 0 < c) :
    ∃ (n : ℕ) (r : Fin n → ℝ), (∀ i, 0 < r i) ∧ ∑ i, r i ≤ B ∧ X ≤ n * c := by
  sorry

/-- A holder of rights under a decision: its rights, its budget, its term. -/
structure Holder (R : Type) where
  rights : Finset R
  budget : ℝ
  term : ℕ

/-- A decision's holders, numbered `0, …, count − 1`, and what has been spent under it. -/
structure Desk (R : Type) where
  count : ℕ
  holder : ℕ → Holder R
  spent : ℝ

/-- What a holder can do: pass on the rights `rs` with the budget `b` and the term `t` to a new holder, or spend `x`. -/
inductive DeskStep (R : Type) where
  | delegate (i : ℕ) (rs : Finset R) (b : ℝ) (t : ℕ)
  | spend (i : ℕ) (x : ℝ)

/-- Rights pass only downward: what holder `i` passes on is a subset of its rights, with a budget moved out of its
own and a term no longer than its own; it spends only from its budget. -/
def DeskStep.Valid {R : Type} (d : Desk R) : DeskStep R → Prop
  | .delegate i rs b t => i < d.count ∧ rs ⊆ (d.holder i).rights ∧ 0 ≤ b ∧ b ≤ (d.holder i).budget ∧
      t ≤ (d.holder i).term
  | .spend i x => i < d.count ∧ 0 ≤ x ∧ x ≤ (d.holder i).budget

/-- The desk after a step. -/
def DeskStep.apply {R : Type} (d : Desk R) : DeskStep R → Desk R
  | .delegate i rs b t =>
      { count := d.count + 1
        holder := fun j => if j = d.count then ⟨rs, b, t⟩
          else if j = i then ⟨(d.holder i).rights, (d.holder i).budget - b, (d.holder i).term⟩ else d.holder j
        spent := d.spent }
  | .spend i x =>
      { count := d.count
        holder := fun j => if j = i then ⟨(d.holder i).rights, (d.holder i).budget - x, (d.holder i).term⟩
          else d.holder j
        spent := d.spent + x }

/-- The desk after a list of steps. -/
def runDesk {R : Type} : Desk R → List (DeskStep R) → Desk R
  | d, [] => d
  | d, s :: ss => runDesk (DeskStep.apply d s) ss

/-- Every step of the list is valid when it is taken. -/
def ValidDesk {R : Type} : Desk R → List (DeskStep R) → Prop
  | _, [] => True
  | d, s :: ss => DeskStep.Valid d s ∧ ValidDesk (DeskStep.apply d s) ss

/-- **Rights pass only downward (Section 13, "What a decision can grant").** Along any valid run: what has been spent
plus every holder's budget is what it was at the start (budgets divide and never copy); every holder's rights lie
within one starting holder's rights and its term within that holder's term, so no holder receives the union of what
two held; and if the starting budgets are nonnegative, every budget stays nonnegative and what is spent stays within
what there was to spend. -/
theorem delegation_bounded {R : Type} (d₀ : Desk R) (ss : List (DeskStep R)) (hv : ValidDesk d₀ ss) :
    (runDesk d₀ ss).spent + ∑ j ∈ Finset.range (runDesk d₀ ss).count, ((runDesk d₀ ss).holder j).budget =
        d₀.spent + ∑ j ∈ Finset.range d₀.count, (d₀.holder j).budget ∧
      (∀ j < (runDesk d₀ ss).count, ∃ i < d₀.count,
        ((runDesk d₀ ss).holder j).rights ⊆ (d₀.holder i).rights ∧
          ((runDesk d₀ ss).holder j).term ≤ (d₀.holder i).term) ∧
      ((∀ i < d₀.count, 0 ≤ (d₀.holder i).budget) →
        (∀ j < (runDesk d₀ ss).count, 0 ≤ ((runDesk d₀ ss).holder j).budget) ∧
          (runDesk d₀ ss).spent ≤ d₀.spent + ∑ j ∈ Finset.range d₀.count, (d₀.holder j).budget) := by
  sorry

/-- **Marks follow routes (Section 13, "What a decision can grant").** Let data flow along `flow`; let a mark pass
along every flow that is not endorsed (whatever the data say), and let no protected store or sealed successor be
marked. Then every route from a marked source (outside input) to a protected node passes an endorsement, a
veto-capable visit. -/
theorem routes_pass_endorsement {V : Type} (marked prot : V → Prop) (flow endorsed : V → V → Prop)
    (hfollow : ∀ u v, flow u v → marked u → ¬ endorsed u v → marked v) (hprot : ∀ v, prot v → ¬ marked v)
    (p : ℕ → V) (k : ℕ) (h0 : marked (p 0)) (hstep : ∀ i < k, flow (p i) (p (i + 1))) (hk : prot (p k)) :
    ∃ i < k, endorsed (p i) (p (i + 1)) := by
  sorry

/-- **A captured layer (Section 13, "A desk in layers").** A request is admitted when every layer passes it. If layer
`j` is fooled or captured and passes whatever it likes (`pj`), whatever is admitted is still passed by every other
layer. -/
theorem captured_layer {ι ρ : Type} (pass : ι → ρ → Bool) (j : ι) (pj : ρ → Bool) (r : ρ)
    (hadm : ∀ i, Function.update pass j pj i r = true) : ∀ i, i ≠ j → pass i r = true := by
  sorry

/-- The registry's record for Proposition 13.5. Obligations are identifiers `i : I`, each with a fixed amount `amt i`
(a debit or reservation of the ledger, an open hold or referral, a trial, the lock window of a deposit, a forfeit)
and an owner `owner i`; `live` are the parties that exist; a deposit `d : D` backs at most one party, `backs d`. -/
structure Registry (P I D : Type) where
  owner : I → P
  amt : I → ℝ
  live : Finset P
  backs : D → Option P

/-- The events of Proposition 13.5, each the exit of the parties it ends and the entry of the party it makes.
`merge E n`: the parties `E` end and `n` is made (a transfer of control or a change of name is a merge of one party).
`fork s n d`: `n` is made from `s`, which goes on, and enters through the room with a deposit `d` of its own.
`enter n d`: a fresh entry with the deposit `d`. -/
inductive Change (P D : Type) where
  | merge (E : Finset P) (n : P)
  | fork (s n : P) (d : D)
  | enter (n : P) (d : D)

/-- The record after an event: (i) the party a merge makes carries every obligation of the parties it ends, each
identifier once, and the deposits that backed them; (ii) a party a fork makes is backed only by its own deposit,
and the obligations stay with the party it came from. -/
def Change.apply {P I D : Type} : Change P D → Registry P I D → Registry P I D
  | .merge E n, R =>
      { owner := fun i => if R.owner i ∈ E then n else R.owner i
        amt := R.amt
        live := insert n (R.live \ E)
        backs := fun d => (R.backs d).map fun p => if p ∈ E then n else p }
  | .fork _ n d, R =>
      { owner := R.owner
        amt := R.amt
        live := insert n R.live
        backs := fun d' => if d' = d then some n else R.backs d' }
  | .enter n d, R =>
      { owner := R.owner
        amt := R.amt
        live := insert n R.live
        backs := fun d' => if d' = d then some n else R.backs d' }

/-- When an event may take place: a merge ends live parties and makes a new one; a fork comes from a live party and
makes a new one with a deposit not yet backing anyone; an entry makes a new party with such a deposit. -/
def Change.Valid {P I D : Type} : Change P D → Registry P I D → Prop
  | .merge E n, R => E ⊆ R.live ∧ n ∉ R.live
  | .fork s n d, R => s ∈ R.live ∧ n ∉ R.live ∧ R.backs d = none
  | .enter n d, R => n ∉ R.live ∧ R.backs d = none

/-- The record after a list of events. -/
def applyAll {P I D : Type} : Registry P I D → List (Change P D) → Registry P I D
  | R, [] => R
  | R, c :: cs => applyAll (Change.apply c R) cs

/-- The adversary's parties after an event: a party made by a merge that ends one of them is its own, a fork of one
of them is its own, and so is any fresh entry under a name in `A`. -/
def Change.follow {P D : Type} (A : Finset P) : Change P D → Finset P → Finset P
  | .merge E n, S => if (E ∩ S).Nonempty then insert n (S \ E) else S
  | .fork s n _, S => if s ∈ S then insert n S else S
  | .enter n _, S => if n ∈ A then insert n S else S

/-- The adversary's parties after a list of events. -/
def followAll {P D : Type} (A : Finset P) : Finset P → List (Change P D) → Finset P
  | S, [] => S
  | S, c :: cs => followAll A (Change.follow A c S) cs

/-- The deposits an event brings through the room: one for a fork or an entry, none for a merge. -/
def Change.fresh {P D : Type} : Change P D → ℕ
  | .merge _ _ => 0
  | .fork _ _ _ => 1
  | .enter _ _ => 1

/-- The parties a deposit backs: the units of Proposition 13.6 counted by controlling party. -/
def backed {P I D : Type} [Fintype P] (R : Registry P I D) : Finset P :=
  Finset.univ.filter fun p => ∃ d, R.backs d = some p

/-- **Proposition 13.5 (what a change of control carries), the records.** No sequence of transfers, mergers, forks
and changes of name deletes an obligation or changes its amount: the ledger is not credited, no reservation is
shortened, no hold, referral, trial count, lock window or forfeit ends; and if every obligation is owned by a live
party at the start, it is owned by a live party after any sequence. -/
theorem changes_keep_records {P I D : Type} (R₀ : Registry P I D) (cs : List (Change P D))
    (hown : ∀ i, R₀.owner i ∈ R₀.live) :
    (applyAll R₀ cs).amt = R₀.amt ∧ ∀ i, (applyAll R₀ cs).owner i ∈ (applyAll R₀ cs).live := by
  sorry

/-- **Proposition 13.5, part (i).** The party a valid merge makes carries every obligation of the parties it ends,
each counted once: any quantity summed over identifiers is, over the made party's, what it was over the ended
parties'. -/
theorem merge_carries {P I D : Type} [Fintype I] (R : Registry P I D) (E : Finset P) (n : P)
    (hv : (Change.merge E n : Change P D).Valid R) (hown : ∀ i, R.owner i ∈ R.live) (f : I → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => ((Change.merge E n : Change P D).apply R).owner i = n), f i =
      ∑ i ∈ Finset.univ.filter (fun i => R.owner i ∈ E), f i := by
  sorry

/-- **Proposition 13.5, the coalition.** Follow the adversary's parties through any sequence of events (`followAll`).
Any nonnegative quantity counted against them (the forfeits against the deposits that back them, their debits,
holds and lock windows) is at least what it was at the start. -/
theorem coalition_keeps_obligations {P I D : Type} [Fintype I] (R₀ : Registry P I D) (cs : List (Change P D))
    (A S₀ : Finset P) (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ Finset.univ.filter (fun i => R₀.owner i ∈ S₀), f i ≤
      ∑ i ∈ Finset.univ.filter (fun i => (applyAll R₀ cs).owner i ∈ followAll A S₀ cs), f i := by
  sorry

/-- **Proposition 13.5, part (ii): units only through the room.** The parties backed by a deposit rise in number only
through events that bring a deposit of their own through the room: after any sequence of events there are at most
as many as at the start plus the number of forks and entries. -/
theorem units_only_by_entry {P I D : Type} [Fintype P] (R₀ : Registry P I D) (cs : List (Change P D)) :
    (backed (applyAll R₀ cs)).card ≤ (backed R₀).card + (cs.map Change.fresh).sum := by
  sorry

/-- **Seats rebuilt before they fail (Section 13).** If a seat is compromised in each round, given the past, with
chance at most `p`, `0 ≤ p ≤ 1`, and it is rebuilt from a clean source at least every `W` rounds, then `w ≤ W` rounds
after its last rebuild it is compromised with chance at most `1 − (1 − p)^W`. -/
theorem rebuilt_seat_le (p : ℝ) (q : ℕ → ℝ) (W w : ℕ) (hqp : ∀ i, q i ≤ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hw : w ≤ W) : 1 - ∏ i ∈ Finset.range w, (1 - q i) ≤ 1 - (1 - p) ^ W := by
  sorry

/-- **Offers, worked (Section 13, after Propositions 13.6 and 13.7).** In the round of `Veil.Worked.worked_round_cap`
(`k = 2`, `q̄ = 6/100`, detection `9/10`, the floor `s = 1/100`, `c = γ·ῑ(2)`, `a = 9·10⁻⁵`, `m = 6`, `U` for 90 records
of `10⁻⁷` and 10 of `10⁻⁵`):
* with a planted share of `1/51` and a planted mistake costing `100` (Proposition 14.6 at `e = r = 0`), a payment `g`
  leaves a holder correct exactly when `g < 2`;
* if `2%` of honest seats take an offer, `q̄' = 0.0788`, the escape chance at two authorizers is `0.0389`, not the
  certified `0.0335`, and the common cap falls to `0.2628` (work `26.28`);
* at `10%` the least `k` for the target `0.015` rises from three to four;
* with none taken, `431` offers certify `b ≤ 2%` at `δ_s = 1/6000`;
* a co-signer of the requester's choosing leaves the escape chance at two authorizers `0.162`, against `0.033` for a
  drawn one. -/
theorem worked_offers (c c' U a ρ₂ ρ₁₀ : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hρ₂ : ρ₂ = (6 / 100 + (1 - 6 / 100) * (2 / 100)) + (1 - (6 / 100 + (1 - 6 / 100) * (2 / 100))) * (1 - 9 / 10))
    (hc' : c' = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * ρ₂ ^ 2))
    (hρ₁₀ : ρ₁₀ = (6 / 100 + (1 - 6 / 100) * (10 / 100)) +
      (1 - (6 / 100 + (1 - 6 / 100) * (10 / 100))) * (1 - 9 / 10))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    (∀ g : ℝ, 0 ≤ g → (g / (g + (1 - 0) * (100 - 0)) < 1 / 51 ↔ g < 2)) ∧
      (6 / 100 + (1 - 6 / 100) * (2 / 100) : ℝ) = 197 / 2500 ∧
      |(1 / 100 + (1 - 1 / 100) * ρ₂ ^ 2) - 389 / 10000| ≤ 5 / 100000 ∧
      |(1 / 100 + (1 - 1 / 100) * (77 / 500 : ℝ) ^ 2) - 335 / 10000| ≤ 5 / 100000 ∧
      |a / (c' * 6 + U) - 2628 / 10000| ≤ 5 / 100000 ∧
      |100 * (a / (c' * 6 + U)) - 2628 / 100| ≤ 5 / 1000 ∧
      (15 / 1000 : ℝ) < 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2 ∧
      (1 / 100 + (1 - 1 / 100) * (77 / 500 : ℝ) ^ 3) ≤ 15 / 1000 ∧
      (15 / 1000 : ℝ) < 1 / 100 + (1 - 1 / 100) * ρ₁₀ ^ 3 ∧ 1 / 100 + (1 - 1 / 100) * ρ₁₀ ^ 4 ≤ 15 / 1000 ∧
      (∀ n : ℕ, 0 < n → (1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / n) ≤ 2 / 100 ↔ 431 ≤ n)) ∧
      |(1 / 100 + (1 - 1 / 100) * (77 / 500 : ℝ)) - 162 / 1000| ≤ 5 / 10000 ∧
      |(1 / 100 + (1 - 1 / 100) * (77 / 500 : ℝ) ^ 2) - 33 / 1000| ≤ 5 / 10000 := by
  sorry

/-- **Succession, worked (Section 13, after Proposition 13.5).** In the same round, a fork that kept half a deposit
for each of two parties would turn five priced fronts into ten, so that the adversary holds `11` units where the
regime counts `6`; at the round's cap the certified hazard is then `(11c + U)/(6c + U) = 1.54` times the allotment.
Each good-record party (`u_p = 10⁻⁷`) that renews its configuration every round adds `u₀ − u_p` (`u₀ = 10⁻⁵`) to `U`:
the common cap `a/(6c + U')` falls to `0.2814` with one such party and `0.2201` with ten. -/
theorem worked_succession (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    2 * 5 + 1 = 11 ∧ 5 + 1 = 6 ∧
      |(11 * c + U) / (6 * c + U) - 154 / 100| ≤ 5 / 1000 ∧
      |a / (c * 6 + (U + 1 * (1 / 10 ^ 5 - 1 / 10 ^ 7))) - 2814 / 10000| ≤ 5 / 100000 ∧
      |a / (c * 6 + (U + 10 * (1 / 10 ^ 5 - 1 / 10 ^ 7))) - 2201 / 10000| ≤ 5 / 100000 := by
  sorry

/-- **The bottleneck's counts, worked (Section 13).**
* Grants made apart (after Proposition 13.3): two grants of `3/50` each fit a free allowance of `1/10` alone and take
  `3/25` together; two services needing `6` each fit a fallback of `10` alone and need `12` together; with `100`
  seats, a quorum of `67` and a coalition of `32`, the margin for lost seats is one, so two withdrawals leave the
  quorum dead.
* A duty on the clock: detection in `2`, a switch of `1` and a run of `3` meet a deadline of `8`; detection in `4` and
  a switch of `2` do not.
* A decision of `10` rounds at `9·10⁻⁶` a round reaches `9·10⁻⁵`, and `9.9·10⁻⁵` if stopping takes a round more.
* Seats (after Proposition 13.6): with `z = 34`, one unit the counts miss at the cap of `5` brings six units and the
  room of `2` to `37`, and seven units at the cap can reach it (at most `7·5 + 2 = 37` seats, each unit at the cap and
  the room the coalition's: a possibility, not an equality); at a cap of `3` the six hold `20` and four hidden units fit,
  five do not; at least `⌈98/3⌉ = 33` units hold seats instead of `⌈98/5⌉ = 20`.
* Quorums that lose seats (after Proposition 13.9): no quorum among `100` tolerates `32` captured and `2` lost
  (`N ≥ 3f + 2x + 1` fails); tolerating `15` lost beside `32` captured takes `127` seats; with `31` seats cut off the
  quorum of `67` stays live, and with a coalition of `32` withholding as well it does not. -/
theorem worked_bottleneck_counts :
    (3 / 50 : ℝ) ≤ 1 / 10 ∧ (1 / 10 : ℝ) < 3 / 50 + 3 / 50 ∧ (3 / 50 + 3 / 50 : ℝ) = 3 / 25 ∧
      6 ≤ 10 ∧ 10 < 6 + 6 ∧ 67 + 32 + 1 ≤ 100 ∧ 100 < 67 + 32 + 2 ∧
      2 + 1 + 3 ≤ 8 ∧ 8 < 4 + 2 + 3 ∧
      (10 * (9 / 10 ^ 6) : ℝ) = 9 / 10 ^ 5 ∧ (11 * (9 / 10 ^ 6) : ℝ) = 99 / 10 ^ 6 ∧
      harmfulLevel 100 67 = 34 ∧ 34 ≤ 6 * 5 + 2 + 5 ∧ 34 ≤ 7 * 5 + 2 ∧
      6 * 3 + 2 = 20 ∧ 6 * 3 + 2 + 4 * 3 < 34 ∧ 34 ≤ 6 * 3 + 2 + 5 * 3 ∧
      (98 + 3 - 1) / 3 = 33 ∧ (98 + 5 - 1) / 5 = 20 ∧
      100 < 3 * 32 + 2 * 2 + 1 ∧ 3 * 32 + 2 * 15 + 1 = 127 ∧ 67 + 31 ≤ 100 ∧ 100 < 67 + 31 + 32 := by
  sorry

/-! ## Section 14 -/

/-- The weight of the outcome `ω` when event `i` occurs with chance `p i`, independently. -/
def bernWeight {n : ℕ} (p : Fin n → ℝ) (ω : Fin n → Bool) : ℝ :=
  ∏ i, if ω i then p i else 1 - p i

/-- **A reporting channel's rate (Section 14, "Review under a flood").** If the regime's own checks surface hidden
evidence in a round with chance `λ`, and a channel finds, independently of them, a share `r` of what they have not
found, the evidence surfaces in the round with chance `1 − (1 − λ)(1 − r)`. -/
theorem combined_rate (lam r : ℝ) :
    ∑ ω : Fin 2 → Bool, bernWeight ![lam, r] ω * (if ω 0 || ω 1 then 1 else 0) = 1 - (1 - lam) * (1 - r) := by
  sorry

/-- **The reporting channel, worked (Section 14).** At `λ = 1/50` and `r = 1/100` the rate is `149/5000`; the least
window for `z = 1/20` falls from `149` rounds (`Veil.lock_example`) to `100`; and an attempt found at once with chance
`1/10` or later at the rate is found within `50` rounds with chance `0.802`, against `0.672` without the channel. -/
theorem worked_report_channel :
    1 - (1 - 1 / 50 : ℝ) * (1 - 1 / 100) = 149 / 5000 ∧
      (1 - 149 / 5000 : ℝ) ^ 100 ≤ 1 / 20 ∧ (1 / 20 : ℝ) < (1 - 149 / 5000) ^ 99 ∧
      |1 / 10 + (1 - 1 / 10) * (1 - (1 - 149 / 5000 : ℝ) ^ 50) - 802 / 1000| ≤ 5 / 10000 ∧
      |1 / 10 + (1 - 1 / 10) * (1 - (1 - 1 / 50 : ℝ) ^ 50) - 672 / 1000| ≤ 5 / 10000 := by
  sorry

/-- The escape bound `ῑ(k) = s + (1 − s)·ρ^k` at `k` authorizers. -/
def escBound (s ρ : ℝ) (k : ℕ) : ℝ := s + (1 - s) * ρ ^ k

/-- **Each step is `ρ_A` times the last (Section 14, after Proposition 14.4).** What the `(k + 2)`-th authorizer
saves is `ρ_A` times what the `(k + 1)`-th saves; so the ratio of two successive savings is `1/ρ_A`. -/
theorem escape_step_ratio (s ρ : ℝ) (k : ℕ) :
    escBound s ρ (k + 1) - escBound s ρ (k + 2) = ρ * (escBound s ρ k - escBound s ρ (k + 1)) := by
  sorry

/-- **The steps, worked (Section 14, after Proposition 14.4).** ON HOLD (the conjunct for the move, `9.5·10⁻⁵`, reads
the hazard as adding over classes, Proposition 14.4(1)): paper statement under review. In the worked round (`s = 1/100`, `ρ_A = 77/500`), the
third authorizer saves `0.0199` per unit of exposure and the second `0.129`, a ratio of exactly `1/ρ_A = 500/77`,
`6.49`. With half of every party's exposure, at the common cap `θ = a/(6c + U)`, in each of two classes, moving the
second authorizer of one class to be the third of the other raises the hazard `γ·6·(θ/2)·(0.129 − 0.0199)` by
`9.5·10⁻⁵`; and the worst class's escape bound rises from `ῑ(2) = 0.0335` to `ῑ(1) = 0.162`. -/
theorem worked_escape_steps (c U a : ℝ) (hc : c = 1 / 1000 * escBound (1 / 100) (77 / 500) 2)
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    |escBound (1 / 100) (77 / 500) 1 - escBound (1 / 100) (77 / 500) 2 - 129 / 1000| ≤ 5 / 10000 ∧
      |escBound (1 / 100) (77 / 500) 2 - escBound (1 / 100) (77 / 500) 3 - 199 / 10000| ≤ 5 / 100000 ∧
      (escBound (1 / 100) (77 / 500) 1 - escBound (1 / 100) (77 / 500) 2) /
          (escBound (1 / 100) (77 / 500) 2 - escBound (1 / 100) (77 / 500) 3) = 500 / 77 ∧
      |(500 / 77 : ℝ) - 649 / 100| ≤ 5 / 1000 ∧
      |1 / 1000 * 6 * (a / (6 * c + U) / 2) *
          ((escBound (1 / 100) (77 / 500) 1 - escBound (1 / 100) (77 / 500) 2) -
            (escBound (1 / 100) (77 / 500) 2 - escBound (1 / 100) (77 / 500) 3)) - 95 / 1000000| ≤ 5 / 10000000 ∧
      |escBound (1 / 100) (77 / 500) 2 - 335 / 10000| ≤ 5 / 100000 ∧
      |escBound (1 / 100) (77 / 500) 1 - 162 / 1000| ≤ 5 / 10000 := by
  sorry

/-- **The move on a box, worked (Section 14, after Proposition 14.4).** ON HOLD (Proposition 14.4(4)): paper
statement under review. On the box `ρ_A ∈ [0.12, 0.154]`,
`s ∈ [0, 1/100]`: the ratio of the second authorizer's saving to the third's, `1/ρ_A`, is largest at `ρ_A = 0.12`,
where it is `8.33`; and the largest saving of the second, `(1 − s)ρ(1 − ρ)`, over the least saving of the third,
`(1 − s)ρ²(1 − ρ)`, each over the whole box, is `10.39`. -/
theorem worked_escape_box :
    (∀ ρ ∈ Set.Icc (12 / 100 : ℝ) (154 / 1000), 1 / ρ ≤ 1 / (12 / 100)) ∧ |1 / (12 / 100 : ℝ) - 833 / 100| ≤ 5 / 1000 ∧
      (∀ ρ ∈ Set.Icc (12 / 100 : ℝ) (154 / 1000), ∀ s ∈ Set.Icc (0 : ℝ) (1 / 100),
        (1 - s) * ρ * (1 - ρ) ≤ (1 - 0) * (154 / 1000) * (1 - 154 / 1000) ∧
          (1 - 1 / 100) * (12 / 100) ^ 2 * (1 - 12 / 100) ≤ (1 - s) * ρ ^ 2 * (1 - ρ)) ∧
      |(1 - 0) * (154 / 1000 : ℝ) * (1 - 154 / 1000) / ((1 - 1 / 100) * (12 / 100) ^ 2 * (1 - 12 / 100)) -
          1039 / 100| ≤ 5 / 1000 := by
  sorry

/-- An effect's route: the visits it makes (`Veil.Visit`: an observation, and whether the visit can veto) and the
state of its destination when the effect takes place, on which its harm depends. -/
structure EffectRoute (S : Type) where
  visits : List (Visit S)
  acts : S

/-- **Proposition 14.5 (check and effect in one step), first part.** A route on which the destination's state is
changed after the check shows at the check (its only veto-capable visit, `hC`) the observation `s` that a required
route also shows at a veto-capable visit. Then no public gate passes the required route and stops the changed one.
-/
theorem check_then_change {S : Type} (s : S) (R C : List (Visit S))
    (hR : ∃ v ∈ R, v.veto = true ∧ v.obs = s) (hC : ∀ v ∈ C, v.veto = true → v.obs = s) :
    ¬ ∃ g : S → Bool, passes g R = true ∧ passes g C = false := by
  sorry

/-- **Proposition 14.5, second part.** If the check and the effect are one step, every veto-capable visit of the
route observes the state the effect acts on; then, when there is such a visit, the public gate that permits exactly
the harmless states passes the route exactly when its effect is harmless. -/
theorem one_step_enforces {S : Type} (harm : S → Bool) (r : EffectRoute S)
    (hone : ∀ v ∈ r.visits, v.veto = true → v.obs = r.acts) (hv : ∃ v ∈ r.visits, v.veto = true) :
    passes (fun o => !harm o) r.visits = !harm r.acts := by
  sorry

/-- **Order of service, worked (Section 14, Proposition 14.3 and before it).** ON HOLD (the numbers are Proposition
14.3(1)'s and (2)'s bounds; only their arithmetic is stated): paper statement under review. Review completes `Ω = 20` a round after
`T = 1`; an urgent class of burst `10` and rate `2` is served first, the rest (burst `40`, rate `14`) after it.
* Urgent work waits at most `T + (Ω·τ_R + 10)/Ω`: `1.5`, `2`, `2.5` and `3.5` rounds when reviews hold a seat `0`,
  `1/2`, `1` and `2` rounds; the rest wait at most `T_2 + 40/R_2 = 35/9`, within `3.9`, with `R_2 = 20 − 2` and
  `T_2 = (Ω·T + 10)/R_2`.
* A reserve of `5` gives the urgent class `1 + 10/5 = 3` rounds and the rest `1 + 40/15`, `3.7`; it beats order of
  service exactly when reviews hold a seat more than `1.5` rounds, and a reserve of `10` more than half a round.
* Seats of `5` a round that start nothing they cannot leave give `T + min(10/5, (15·τ_R + 10)/20)`: `1.5`, `1.875`,
  `2.25` and `3` at the same holds, never worse than either. -/
theorem worked_order_of_service :
    (1 + (20 * 0 + 10) / 20 : ℝ) = 3 / 2 ∧ (1 + (20 * (1 / 2) + 10) / 20 : ℝ) = 2 ∧
      (1 + (20 * 1 + 10) / 20 : ℝ) = 5 / 2 ∧ (1 + (20 * 2 + 10) / 20 : ℝ) = 7 / 2 ∧
      ((20 * 1 + 0 + 10) / (20 - 2) + 40 / (20 - 2) : ℝ) = 35 / 9 ∧ |(35 / 9 : ℝ) - 39 / 10| ≤ 5 / 100 ∧
      (1 + 10 / 5 : ℝ) = 3 ∧ |(1 + 40 / 15 : ℝ) - 37 / 10| ≤ 5 / 100 ∧
      (∀ τ : ℝ, 0 ≤ τ → ((1 + 10 / 5 : ℝ) < 1 + (20 * τ + 10) / 20 ↔ 3 / 2 < τ)) ∧
      (∀ τ : ℝ, 0 ≤ τ → ((1 + 10 / 10 : ℝ) < 1 + (20 * τ + 10) / 20 ↔ 1 / 2 < τ)) ∧
      (1 + min (10 / 5) ((15 * 0 + 10) / 20) : ℝ) = 3 / 2 ∧
      (1 + min (10 / 5) ((15 * (1 / 2) + 10) / 20) : ℝ) = 15 / 8 ∧
      (1 + min (10 / 5) ((15 * 1 + 10) / 20) : ℝ) = 9 / 4 ∧
      (1 + min (10 / 5) ((15 * 2 + 10) / 20) : ℝ) = 3 ∧
      (∀ τ : ℝ, 0 ≤ τ → 1 + min (10 / 5) ((15 * τ + 10) / 20) ≤ min (1 + 10 / 5) (1 + (20 * τ + 10) / 20)) := by
  sorry

/-- **The defenses, worked (Section 14).**
* A party that pays its own judge adds its leverage to the gain: a leverage of `10` raises the share of plants
  needed from `1/101` to `11/111` (Proposition 14.6 at `g = 1 + 10`, `e = r = 0`, `L = 100`).
* With `5` bad records expected in a checker's data, an answer certified at `100` changes with chance at most
  `5/101`, `0.0495`, and at `500` at most `5/501`, `0.0100`.
* With none passed, `83` planted copies certify a pass chance below `1/10` at `δ_s = 1/6000`, while `8` certify only
  `0.66`.
* Inputs (Proposition 14.7): with `ε₂ = 1/100`, `n_ε + 1 = 100`, screening that stops `99%` and `10⁸` units, the
  coalition and newcomers may supply a share `10⁻⁶`, `100` units; at `B_k = 1/10`, `1,000`.
* Input the adversary can reach (Section 14, "Influence through shared state"): if a tenth of all exposure reads it,
  charged at `c` beside the deliberate term, the common cap `a/(c·(6 + 100/10) + U)` falls to `0.140`; if all of it
  does, `a/(c·(6 + 100) + U)`, to `0.025`. -/
theorem worked_defense_numbers (c U a : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2))
    (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) (ha : a = 9 / 100000) :
    ((1 + 10 : ℝ) + 0) / (((1 + 10) + 0) + (1 - 0) * (100 - 0)) = 11 / 111 ∧
      |(5 : ℝ) / (100 + 1) - 495 / 10000| ≤ 5 / 100000 ∧ |(5 : ℝ) / (500 + 1) - 100 / 10000| ≤ 5 / 100000 ∧
      (∀ n : ℕ, 0 < n → (1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / n) ≤ 1 / 10 ↔ 83 ≤ n)) ∧
      |1 - (1 / 6000 : ℝ) ^ ((1 : ℝ) / 8) - 66 / 100| ≤ 5 / 1000 ∧
      (1 / 100 : ℝ) * 100 / ((1 - 99 / 100) * 10 ^ 8) = 1 / 10 ^ 6 ∧ (1 / 10 ^ 6 : ℝ) * 10 ^ 8 = 100 ∧
      (100 : ℝ) / (1 / 10) = 1000 ∧
      |a / (c * (6 + 100 / 10) + U) - 140 / 1000| ≤ 5 / 10000 ∧
      |a / (c * (6 + 100) + U) - 25 / 1000| ≤ 5 / 10000 := by
  sorry

end Veil.Effects
