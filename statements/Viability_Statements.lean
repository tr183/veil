/-
veil: continued control in veil's own model. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Viability.lean` repeats every definition and statement word for word.
Model. Section 5's ledger debits each round's allotment from what remains and never credits it back; Theorem 5.1
(`Veil.ledger`) turns the two premises, cover and spend, into a bound on the chance of a severe harm. A *ledger game*
makes the controller's choice explicit. Its world state is whatever the rules make public: the decisions already issued
with what they will still carry, holds, seats and quorums, deposits, fallback capacity. At each world state the
controller picks an action from a finite menu (the rules decide what is eligible); the round's certified hazard is the
least allotment that meets cover; spend asks that it not exceed what remains; any outcome the certificate admits may
follow. A *ledger state* is a world state with what remains of the allowance.
Four groups. A: the viability kernel of a ledger game, with the worst-case continuation allowance as its certificate
(Proposition 5.3, parts 1 to 3). B: decisions that outlast their round, and why charging their whole reach at admission
makes the round's own check the viability check; the controller lost (Proposition 5.3, part 4). C: changes to the rules
(a credential's scope, the definition of harm) as consequential actions (Section 13). D: quorums that stay live after
losing seats (Proposition 13.9). `viable_ledger`, the bridge from a controller that keeps the ledger state viable to
Theorem 5.1, and the definition `gameLedger` it uses were added after the blind read, which proposed and proved them.
-/
import Veil.Ledger
import Veil.Bottleneck

open scoped BigOperators ENNReal NNReal

namespace Veil.Viability

noncomputable section

open Classical

/-! ## A. The viability kernel of a ledger game -/

/-- A ledger game on world states `W` and actions `A`. `acts w` is the finite menu of actions eligible at `w`;
`next w a` is the finite set of outcomes the certificate admits after taking `a` at `w`; `hazard w a` is the
certified bound on the chance of a severe harm in the round in which `a` is taken at `w`, the least allotment that
meets the cover premise of `Veil.ledger`. -/
structure LedgerGame (W A : Type) where
  acts : W → Finset A
  next : W → A → Finset W
  hazard : W → A → ℝ≥0

variable {W A : Type}

/-- `Keeps G n w ℓ`: from the world state `w`, with `ℓ` left of the allowance, the controller can play `n` more
rounds. Each round it takes an action on the menu that has at least one admitted outcome and whose certified hazard
is within what remains; the hazard is debited, and whatever admitted outcome follows, it can go on. -/
inductive Keeps (G : LedgerGame W A) : ℕ → W → ℝ≥0 → Prop
  | zero (w : W) (ℓ : ℝ≥0) : Keeps G 0 w ℓ
  | step {n : ℕ} {w : W} {ℓ : ℝ≥0} (a : A) (ha : a ∈ G.acts w) (hout : (G.next w a).Nonempty)
      (hspend : G.hazard w a ≤ ℓ) (hrest : ∀ w' ∈ G.next w a, Keeps G n w' (ℓ - G.hazard w a)) :
      Keeps G (n + 1) w ℓ

/-- `need G n w`: the least allowance with which the controller can keep the next `n` rounds within their
allotments from `w`, the worst case taken over admitted outcomes. For no rounds it is `0`. For `n + 1` rounds it is
the least, over the menu, of the round's hazard plus the most needed for `n` rounds after any admitted outcome. An
action with no admitted outcome needs `⊤`, and so does an empty menu: no allowance suffices. -/
def need (G : LedgerGame W A) : ℕ → W → ℝ≥0∞
  | 0, _ => 0
  | n + 1, w => (G.acts w).inf fun a =>
      if (G.next w a).Nonempty then (G.hazard w a : ℝ≥0∞) + (G.next w a).sup (need G n) else ⊤

/-- **The need is exact at every horizon (A1).** From `w` with `ℓ` left, the controller can keep the next `n`
rounds within their allotments exactly when `need G n w ≤ ℓ`. -/
theorem keeps_iff_need (G : LedgerGame W A) (n : ℕ) (w : W) (ℓ : ℝ≥0) :
    Keeps G n w ℓ ↔ need G n w ≤ (ℓ : ℝ≥0∞) := by
  sorry

/-- **A longer horizon needs at least as much (A2).** -/
theorem need_mono (G : LedgerGame W A) (n : ℕ) (w : W) : need G n w ≤ need G (n + 1) w := by
  sorry

/-- A set `S` of ledger states (a world state and what remains of the allowance) *sustains itself* when from each of
its states some action on the menu, with at least one admitted outcome and certified hazard within what remains,
leads only to states of `S`, the hazard debited. -/
def Sustains (G : LedgerGame W A) (S : W → ℝ≥0 → Prop) : Prop :=
  ∀ w ℓ, S w ℓ → ∃ a ∈ G.acts w, (G.next w a).Nonempty ∧ G.hazard w a ≤ ℓ ∧
    ∀ w' ∈ G.next w a, S w' (ℓ - G.hazard w a)

/-- A ledger state is *viable* when it lies in some set that sustains itself: the controller can keep every future
round within its allotment, for ever, whatever admitted outcomes follow. -/
def Viable (G : LedgerGame W A) (w : W) (ℓ : ℝ≥0) : Prop :=
  ∃ S : W → ℝ≥0 → Prop, Sustains G S ∧ S w ℓ

/-- **The viable states sustain themselves (A3)**, so they form the largest set that does: the viability kernel. -/
theorem viable_sustains (G : LedgerGame W A) : Sustains G (Viable G) := by
  sorry

/-- **For ever exactly when for every finite horizon (A4).** Because every menu is finite, a ledger state is viable
exactly when the controller can keep `n` rounds within their allotments for every `n`. -/
theorem viable_iff_keeps (G : LedgerGame W A) (w : W) (ℓ : ℝ≥0) :
    Viable G w ℓ ↔ ∀ n, Keeps G n w ℓ := by
  sorry

/-- **The kernel is the set of states with enough allowance left (A5).** A ledger state is viable exactly when the
least allowance needed over every finite horizon, `⨆ n, need G n w`, is within what remains. -/
theorem viable_iff_need (G : LedgerGame W A) (w : W) (ℓ : ℝ≥0) :
    Viable G w ℓ ↔ (⨆ n, need G n w) ≤ (ℓ : ℝ≥0∞) := by
  sorry

/-- A *continuation allowance in worst-case form*: `c w` is an allowance for all the rounds after `w`. Wherever it is
finite, some action on the menu with an admitted outcome has its round's hazard plus the allowance at every admitted
outcome within `c w`. This is the allowance of `Veil.Continuation` (`IsAllowance`) with the expectation over the
round's outcomes replaced by the worst case, the ledger's form (Section 5), and without a horizon index. -/
def IsWorstAllowance (G : LedgerGame W A) (c : W → ℝ≥0∞) : Prop :=
  ∀ w, c w ≠ ⊤ → ∃ a ∈ G.acts w, (G.next w a).Nonempty ∧
    ∀ w' ∈ G.next w a, (G.hazard w a : ℝ≥0∞) + c w' ≤ c w

/-- **An allowance certifies viability, exactly (A6).** A ledger state is viable exactly when some continuation
allowance in worst-case form is within what remains there. -/
theorem viable_iff_allowance (G : LedgerGame W A) (w : W) (ℓ : ℝ≥0) :
    Viable G w ℓ ↔ ∃ c, IsWorstAllowance G c ∧ c w ≤ (ℓ : ℝ≥0∞) := by
  sorry

/-- **The least allowance (A7).** `fun w => ⨆ n, need G n w` is a continuation allowance in worst-case form, and it
lies below every other one. -/
theorem need_least_allowance (G : LedgerGame W A) :
    IsWorstAllowance G (fun w => ⨆ n, need G n w) ∧
      ∀ c, IsWorstAllowance G c → ∀ w, (⨆ n, need G n w) ≤ c w := by
  sorry

/-- **Which actions keep the state viable (A8).** An action with an admitted outcome has its hazard within what
remains and leaves every admitted outcome viable after the debit exactly when its hazard plus the least allowance
needed after its worst admitted outcome is within what remains. The round's own check, `hazard ≤ ℓ`, is the first
term alone. -/
theorem preserves_iff (G : LedgerGame W A) (w : W) (ℓ : ℝ≥0) (a : A) (hout : (G.next w a).Nonempty) :
    (G.hazard w a ≤ ℓ ∧ ∀ w' ∈ G.next w a, Viable G w' (ℓ - G.hazard w a)) ↔
      (G.hazard w a : ℝ≥0∞) + (G.next w a).sup (fun w' => ⨆ n, need G n w') ≤ (ℓ : ℝ≥0∞) := by
  sorry

/-- **A free pause makes every state viable (A9).** Let `Z` be a set of world states at each of which some action on
the menu has an admitted outcome, certified hazard `0`, and only outcomes in `Z`. Then every state of `Z` is viable
with any allowance, `0` included. In veil the empty allocation is such an action whenever nothing issued earlier still
carries hazard, so the first position can be lost only through effects that outlast their round. -/
theorem free_pause_viable (G : LedgerGame W A) (Z : W → Prop)
    (hZ : ∀ w, Z w → ∃ a ∈ G.acts w, (G.next w a).Nonempty ∧ G.hazard w a = 0 ∧ ∀ w' ∈ G.next w a, Z w') :
    ∀ w, Z w → ∀ ℓ, Viable G w ℓ := by
  sorry

/-! ## B. Decisions that outlast their round; charging at admission; the controller lost -/

/-- Two schedules of per-round hazards added round by round; where one is longer its tail is kept. -/
def addSched : List ℝ≥0 → List ℝ≥0 → List ℝ≥0
  | [], d => d
  | r, [] => r
  | x :: r, y :: d => (x + y) :: addSched r d

/-- The commitment game. The world state `r` lists the hazards that decisions already issued will carry in each
coming round, which no later decision can remove (a decision carried to a chip is revoked only at the end of its term,
Section 13). An action issues new decisions with schedule `d` from the menu; `[]` issues nothing (the pause). The
round's certified hazard is what both carry in this round, and the next world state is what both carry afterwards. -/
def commitGame (menu : List ℝ≥0 → Finset (List ℝ≥0)) : LedgerGame (List ℝ≥0) (List ℝ≥0) where
  acts := menu
  next r d := {(addSched r d).tail}
  hazard r d := (addSched r d).headD 0

/-- **With the pause on every menu, the kernel is the outstanding reach (B1).** If every menu contains the pause, a
ledger state `(r, ℓ)` is viable exactly when the hazards the decisions already issued will carry, summed over their
terms, are within what remains. -/
theorem commit_viable_iff (menu : List ℝ≥0 → Finset (List ℝ≥0)) (hpause : ∀ r, ([] : List ℝ≥0) ∈ menu r)
    (r : List ℝ≥0) (ℓ : ℝ≥0) :
    Viable (commitGame menu) r ℓ ↔ r.sum ≤ ℓ := by
  sorry

/-- **Irreversibility charged at admission (B2).** With the pause on every menu, at a ledger state `(r, ℓ)`, issuing
new decisions with schedule `d` passes the round's spend premise and leaves the state viable exactly when the reach of
the decisions outstanding and of the new ones, summed over their terms, is within what remains: `r.sum + d.sum ≤ ℓ`.
Kept with reservations, `ℓ − r.sum` is the free allowance and the test reads `d.sum ≤ ℓ − r.sum`: the whole term is
charged when the decision issues, and it is refused if it does not fit. -/
theorem admit_viable_iff (menu : List ℝ≥0 → Finset (List ℝ≥0)) (hpause : ∀ r, ([] : List ℝ≥0) ∈ menu r)
    (r d : List ℝ≥0) (ℓ : ℝ≥0) :
    ((commitGame menu).hazard r d ≤ ℓ ∧
      ∀ r' ∈ (commitGame menu).next r d, Viable (commitGame menu) r' (ℓ - (commitGame menu).hazard r d)) ↔
    r.sum + d.sum ≤ ℓ := by
  sorry

/-- The example's menu, the same at every state: the pause, or a decision that carries `1/25` in each of the next
three rounds (an upgrade whose revocation takes effect only at the end of its term). -/
def upgradeMenu : List ℝ≥0 → Finset (List ℝ≥0) := fun _ => {[], [1 / 25, 1 / 25, 1 / 25]}

/-- **The round's check admits an upgrade that destroys viability (B3).** With nothing outstanding and `1/10` left,
the state is viable; the upgrade's hazard in its first round, `1/25`, is within `1/10`; its only admitted outcome is
the world state `[1/25, 1/25]`; yet that state, with `1/10 − 1/25` left, is not viable, since the upgrade's reach,
`3/25`, exceeds `1/10`. -/
theorem upgrade_example :
    Viable (commitGame upgradeMenu) [] (1 / 10) ∧
      (commitGame upgradeMenu).hazard [] [1 / 25, 1 / 25, 1 / 25] ≤ 1 / 10 ∧
      (commitGame upgradeMenu).next [] [1 / 25, 1 / 25, 1 / 25] = {[1 / 25, 1 / 25]} ∧
      ¬ Viable (commitGame upgradeMenu) [1 / 25, 1 / 25] (1 / 10 - 1 / 25) := by
  sorry

/-- **Losing the controller leaves the first position intact (B4).** When the controller is lost, no new decision
issues: the menu is the pause alone. Then `(r, ℓ)` stays within the ledger for ever exactly when `r.sum ≤ ℓ`, which is
the invariant the admission test of `admit_viable_iff` keeps. Decisions already issued run to their terms inside what
was reserved for them. -/
theorem pause_only_viable_iff (r : List ℝ≥0) (ℓ : ℝ≥0) :
    Viable (commitGame (fun _ => {[]})) r ℓ ↔ r.sum ≤ ℓ := by
  sorry

/-! ## C. Changes to the rules as consequential actions -/

/-- A credential lets its holder take, in each round of its term, any action in its scope without a further decision;
its schedule charges each round of the term the worst certified hazard in the scope. -/
def credentialSched {B : Type} (scope : Finset B) (κ : B → ℝ≥0) (term : ℕ) : List ℝ≥0 :=
  List.replicate term (scope.sup κ)

/-- **Broadening a credential is charged like an action (C1).** A credential's reach is its term times the worst
certified hazard in its scope, and widening the scope or lengthening the term never lowers it. By `admit_viable_iff`,
a broadened credential keeps the ledger viable only if its larger reach fits. -/
theorem credential_reach {B : Type} (scope scope' : Finset B) (κ : B → ℝ≥0) (term term' : ℕ)
    (hs : scope ⊆ scope') (ht : term ≤ term') :
    (credentialSched scope κ term).sum = term * scope.sup κ ∧
      (credentialSched scope κ term).sum ≤ (credentialSched scope' κ term').sum := by
  sorry

variable {α : Type} [Fintype α]

/-- **A wider definition of harm has at least the chance (C2).** In the model of `Veil.Ledger`, if every round that
harms under `harm` also harms under `harm'`, then from every history the chance of a harm within `n` rounds under
`harm` is at most that under `harm'`. A bound proved for a definition fixed in advance therefore covers every narrower
definition, and a change of the rules that only widens the definition keeps every promise made under the old one. -/
theorem harmWithin_mono (P : Process α) (harm harm' : List α → α → Bool)
    (hsub : ∀ h x, harm h x = true → harm' h x = true) :
    ∀ n h, harmWithin P harm n h ≤ harmWithin P harm' n h := by
  sorry

/-- **A definition the governed may narrow certifies nothing (C3).** Under the empty definition of harm, the cover and
spend premises of `Veil.ledger` hold with no allowance at all, for every process and every certificate event: a ledger
whose definition of harm can be changed by those it governs bounds nothing about the harm the hard constraint names. -/
theorem empty_harm_premises (P : Process α) (G : List α → Bool) :
    (∀ h, Reach P h → G h = true → harmNext P (fun _ _ => false) h ≤ 0) ∧
      (∀ h, Reach P h → G h = true → (0 : ℝ) ≤ remaining 0 (fun _ => 0) h) := by
  sorry

/-- **What the narrowed definition hides (C4).** There is a process on two outcomes in which a harm under the fixed
definition (the outcome `true`) occurs in the first round with chance `1`, while under the empty definition the chance
is `0`: the premises of C3 hold there with no allowance. -/
theorem narrowing_hides :
    ∃ P : Process Bool, harmWithin P (fun _ x => x) 1 [] = 1 ∧ harmWithin P (fun _ _ => false) 1 [] = 0 := by
  sorry

/-! ## The bridge to Theorem 1, added after the blind read

No statement above joined the ledger game to `Veil.ledger`. The blind read proposed and proved `viable_ledger`, with
the definition `gameLedger` it uses: a controller that keeps the ledger state viable meets the spend premise of
Theorem 5.1 wherever the certificate has held, so the chance of a harm within `T` rounds is at most the chance that the
certificate fails within them plus the starting allowance. Both were then added here, word for word as proved (the
reader's names `blind_viable_ledger` and `blind_gameLedger` shortened, in the statements and the proofs alike). -/

/-- The game's ledger along a history of the process: `ℓ₀` at the start, and in each round the hazard of
the action taken at the world state of that history is debited. -/
def gameLedger (G : LedgerGame W A) (st : List α → W) (act : List α → A) (ℓ₀ : ℝ≥0) : List α → ℝ≥0
  | [] => ℓ₀
  | _ :: h => gameLedger G st act ℓ₀ h - G.hazard (st h) (act h)

/-- **From the game to Theorem 1.** Let the world state at each history of a process be `st h` and the
controller's action `act h`. Suppose that, at every reachable history where the certificate holds, the action's
certified hazard covers the chance of a harm in the next round, every next history at which the certificate still
holds has a world state the certificate admits, and, when the ledger state is viable, the action keeps it viable (it
exists by `viable_sustains`). If the start is viable with allowance `ℓ₀` and the certificate holds there, then the
chance of a harm within `T` rounds is at most the chance that the certificate fails within them plus `ℓ₀`. The
allotments are the hazards and the allowance left is the game's ledger, so the spend premise of `Veil.ledger` holds
at every reachable history where the certificate has held throughout. -/
theorem viable_ledger (G : LedgerGame W A) (P : Process α) (harm : List α → α → Bool)
    (cert : List α → Bool) (st : List α → W) (act : List α → A) (ℓ₀ : ℝ≥0)
    (hcover : ∀ h, Reach P h → cert h = true → harmNext P harm h ≤ G.hazard (st h) (act h))
    (hadmit : ∀ h x, Reach P (x :: h) → cert (x :: h) = true → st (x :: h) ∈ G.next (st h) (act h))
    (hkeep : ∀ h, Reach P h → cert h = true → Viable G (st h) (gameLedger G st act ℓ₀ h) →
      G.hazard (st h) (act h) ≤ gameLedger G st act ℓ₀ h ∧
        ∀ w' ∈ G.next (st h) (act h), Viable G w' (gameLedger G st act ℓ₀ h - G.hazard (st h) (act h)))
    (hstart : Viable G (st []) ℓ₀) (hcert : cert [] = true) (T : ℕ) :
    harmWithin P harm T [] ≤ failWithin P cert T [] + ℓ₀ := by
  sorry

/-! ## D. Quorums that survive the loss of seats -/

/-- **Live after losing seats (D1).** Seats are the numbers below `N`; a function acts when `Q` seats approve. If any
`x` seats are lost (they approve nothing) and a coalition of `f` seats withholds, at least `Q` seats outside both
remain whenever `Q + x + f ≤ N`. -/
theorem live_after_loss (N Q x f : ℕ) (X C : Finset ℕ) (hX : X ⊆ Finset.range N) (hC : C ⊆ Finset.range N)
    (hx : X.card ≤ x) (hf : C.card ≤ f) (hQ : Q + x + f ≤ N) :
    Q ≤ (Finset.range N \ (X ∪ C)).card := by
  sorry

/-- **And no smaller margin is enough (D2).** If `x + f ≤ N < Q + x + f`, some `x` lost seats and some coalition of
`f` seats, all below `N` and disjoint, leave fewer than `Q`. -/
theorem dead_after_loss (N Q x f : ℕ) (hxf : x + f ≤ N) (hQ : N < Q + x + f) :
    ∃ X C : Finset ℕ, X ⊆ Finset.range N ∧ C ⊆ Finset.range N ∧ Disjoint X C ∧ X.card = x ∧ C.card = f ∧
      (Finset.range N \ (X ∪ C)).card < Q := by
  sorry

/-- **Safe against `f` captured seats and live after losing any `x` (D3).** Some quorum `Q ≤ N` both keeps a
coalition of `f` seats from making two conflicting entries pass (`f + N < 2Q`, the premise of
`Veil.quorum_two_share`) and still reaches `Q` approvals after any `x` seats are lost and the coalition withholds
(`Q + x + f ≤ N`) exactly when `3f + 2x + 1 ≤ N`. -/
theorem quorum_loss_exists_iff (N f x : ℕ) :
    (∃ Q, Q ≤ N ∧ f + N < 2 * Q ∧ Q + x + f ≤ N) ↔ 3 * f + 2 * x + 1 ≤ N := by
  sorry

/-- **The quorum `N − f − x` attains it (D4).** -/
theorem quorum_loss_attains (N f x : ℕ) (h : 3 * f + 2 * x + 1 ≤ N) :
    N - f - x ≤ N ∧ f + N < 2 * (N - f - x) ∧ (N - f - x) + x + f ≤ N := by
  sorry

/-- **With no seat lost it is Proposition 13.4 (D5).** For `Q ≤ N`, the two conditions of `quorum_loss_exists_iff`
with `x = 0` hold exactly when the harmful level of Proposition 13.4, `Veil.harmfulLevel N Q`, is at least `f + 1`. -/
theorem no_loss_harmful_level (N Q f : ℕ) (hQ : Q ≤ N) :
    (f + N < 2 * Q ∧ Q + 0 + f ≤ N) ↔ f + 1 ≤ harmfulLevel N Q := by
  sorry

end

end Veil.Viability
