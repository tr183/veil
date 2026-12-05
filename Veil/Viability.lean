/-
veil: continued control in veil's own model. PROOFS, 4 December 2026.
The definitions and statements are those of statements/Viability_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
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

/-- (helper) `need` for no rounds. -/
theorem need_zero (G : LedgerGame W A) (w : W) : need G 0 w = 0 := rfl

/-- (helper) `need` one round further, unfolded. -/
theorem need_succ (G : LedgerGame W A) (n : ℕ) (w : W) :
    need G (n + 1) w = (G.acts w).inf fun a =>
      if (G.next w a).Nonempty then (G.hazard w a : ℝ≥0∞) + (G.next w a).sup (need G n) else ⊤ := rfl

/-- (helper) A finite hazard plus a need fits in what remains exactly when the hazard fits and the need fits in what
is left after the debit. -/
theorem add_le_iff (h ℓ : ℝ≥0) (x : ℝ≥0∞) :
    (h : ℝ≥0∞) + x ≤ (ℓ : ℝ≥0∞) ↔ h ≤ ℓ ∧ x ≤ ((ℓ - h : ℝ≥0) : ℝ≥0∞) := by
  by_cases hx : x = ⊤
  · subst hx
    simp
  · lift x to ℝ≥0 using hx
    rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ENNReal.coe_le_coe]
    constructor
    · intro hy
      exact ⟨le_trans le_self_add hy, le_tsub_of_add_le_left hy⟩
    · rintro ⟨h1, h2⟩
      calc h + x ≤ h + (ℓ - h) := add_le_add le_rfl h2
        _ = ℓ := add_tsub_cancel_of_le h1

/-- (helper) `Keeps` one round further, unfolded. -/
theorem keeps_succ_iff (G : LedgerGame W A) (n : ℕ) (w : W) (ℓ : ℝ≥0) :
    Keeps G (n + 1) w ℓ ↔ ∃ a ∈ G.acts w, (G.next w a).Nonempty ∧ G.hazard w a ≤ ℓ ∧
      ∀ w' ∈ G.next w a, Keeps G n w' (ℓ - G.hazard w a) := by
  constructor
  · intro hk
    cases hk with
    | step a ha hout hspend hrest => exact ⟨a, ha, hout, hspend, hrest⟩
  · rintro ⟨a, ha, hout, hspend, hrest⟩
    exact Keeps.step a ha hout hspend hrest

/-- **The need is exact at every horizon (A1).** From `w` with `ℓ` left, the controller can keep the next `n`
rounds within their allotments exactly when `need G n w ≤ ℓ`. -/
theorem keeps_iff_need (G : LedgerGame W A) (n : ℕ) (w : W) (ℓ : ℝ≥0) :
    Keeps G n w ℓ ↔ need G n w ≤ (ℓ : ℝ≥0∞) := by
  induction n generalizing w ℓ with
  | zero =>
    rw [need_zero]
    exact ⟨fun _ => zero_le, fun _ => Keeps.zero w ℓ⟩
  | succ n ih =>
    rw [keeps_succ_iff, need_succ, Finset.inf_le_iff ENNReal.coe_lt_top]
    constructor
    · rintro ⟨a, ha, hout, hspend, hrest⟩
      refine ⟨a, ha, ?_⟩
      rw [ite_eq_left hout, add_le_iff, Finset.sup_le_iff]
      exact ⟨hspend, fun w' hw' => (ih w' _).mp (hrest w' hw')⟩
    · rintro ⟨a, ha, hle⟩
      by_cases hout : (G.next w a).Nonempty
      · rw [ite_eq_left hout, add_le_iff, Finset.sup_le_iff] at hle
        exact ⟨a, ha, hout, hle.1, fun w' hw' => (ih w' _).mpr (hle.2 w' hw')⟩
      · rw [ite_eq_right hout] at hle
        exact absurd hle (not_le.mpr ENNReal.coe_lt_top)

/-- **A longer horizon needs at least as much (A2).** -/
theorem need_mono (G : LedgerGame W A) (n : ℕ) (w : W) : need G n w ≤ need G (n + 1) w := by
  induction n generalizing w with
  | zero =>
    rw [need_zero]
    exact zero_le
  | succ n ih =>
    rw [need_succ G n w, need_succ G (n + 1) w]
    refine Finset.inf_mono_fun fun a _ => ?_
    split_ifs
    · exact add_le_add le_rfl (Finset.sup_mono_fun fun w' _ => ih w')
    · exact le_rfl

/-- (helper) `need` grows with the horizon. -/
theorem need_le_of_le (G : LedgerGame W A) (w : W) {n m : ℕ} (hnm : n ≤ m) : need G n w ≤ need G m w :=
  monotone_nat_of_le_succ (fun k => need_mono G k w) hnm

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
  rintro w ℓ ⟨S, hS, hw⟩
  obtain ⟨a, ha, hout, hle, hnext⟩ := hS w ℓ hw
  exact ⟨a, ha, hout, hle, fun w' hw' => ⟨S, hS, hnext w' hw'⟩⟩

/-- (helper) Finitely many actions: if every horizon can be kept, one action serves every horizon. -/
theorem keeps_forever (G : LedgerGame W A) (w : W) (ℓ : ℝ≥0) (hk : ∀ n, Keeps G n w ℓ) :
    ∃ a ∈ G.acts w, (G.next w a).Nonempty ∧ G.hazard w a ≤ ℓ ∧
      ∀ w' ∈ G.next w a, ∀ n, Keeps G n w' (ℓ - G.hazard w a) := by
  have hstep : ∀ n, ∃ a ∈ G.acts w, (if (G.next w a).Nonempty then (G.hazard w a : ℝ≥0∞) +
      (G.next w a).sup (need G n) else ⊤) ≤ (ℓ : ℝ≥0∞) := fun n => by
    have := (keeps_iff_need G (n + 1) w ℓ).mp (hk (n + 1))
    rwa [need_succ, Finset.inf_le_iff ENNReal.coe_lt_top] at this
  have hmono : ∀ a n m, n ≤ m → (if (G.next w a).Nonempty then (G.hazard w a : ℝ≥0∞) +
      (G.next w a).sup (need G n) else ⊤) ≤ (if (G.next w a).Nonempty then (G.hazard w a : ℝ≥0∞) +
      (G.next w a).sup (need G m) else ⊤) := by
    intro a n m hnm
    split_ifs
    · exact add_le_add le_rfl (Finset.sup_mono_fun fun w' _ => need_le_of_le G w' hnm)
    · exact le_rfl
  obtain ⟨a, ha, hall⟩ : ∃ a ∈ G.acts w, ∀ n, (if (G.next w a).Nonempty then (G.hazard w a : ℝ≥0∞) +
      (G.next w a).sup (need G n) else ⊤) ≤ (ℓ : ℝ≥0∞) := by
    by_contra hcon
    push Not at hcon
    choose! N hN using hcon
    obtain ⟨a, ha, hle⟩ := hstep ((G.acts w).sup N)
    exact absurd (le_trans (hmono a (N a) _ (Finset.le_sup ha)) hle) (not_le.mpr (hN a ha))
  have hout : (G.next w a).Nonempty := by
    by_contra hne
    have h0 := hall 0
    rw [ite_eq_right hne] at h0
    exact absurd h0 (not_le.mpr ENNReal.coe_lt_top)
  refine ⟨a, ha, hout, ?_, fun w' hw' n => ?_⟩
  · have h0 := hall 0
    rw [ite_eq_left hout, add_le_iff] at h0
    exact h0.1
  · have hn := hall n
    rw [ite_eq_left hout, add_le_iff, Finset.sup_le_iff] at hn
    exact (keeps_iff_need G n w' _).mpr (hn.2 w' hw')

/-- **For ever exactly when for every finite horizon (A4).** Because every menu is finite, a ledger state is viable
exactly when the controller can keep `n` rounds within their allotments for every `n`. -/
theorem viable_iff_keeps (G : LedgerGame W A) (w : W) (ℓ : ℝ≥0) :
    Viable G w ℓ ↔ ∀ n, Keeps G n w ℓ := by
  constructor
  · rintro ⟨S, hS, hw⟩ n
    induction n generalizing w ℓ with
    | zero => exact Keeps.zero w ℓ
    | succ n ih =>
      obtain ⟨a, ha, hout, hle, hnext⟩ := hS w ℓ hw
      exact Keeps.step a ha hout hle fun w' hw' => ih w' _ (hnext w' hw')
  · intro hall
    refine ⟨fun w ℓ => ∀ n, Keeps G n w ℓ, fun w ℓ hk => ?_, hall⟩
    obtain ⟨a, ha, hout, hle, hrest⟩ := keeps_forever G w ℓ hk
    exact ⟨a, ha, hout, hle, hrest⟩

/-- **The kernel is the set of states with enough allowance left (A5).** A ledger state is viable exactly when the
least allowance needed over every finite horizon, `⨆ n, need G n w`, is within what remains. -/
theorem viable_iff_need (G : LedgerGame W A) (w : W) (ℓ : ℝ≥0) :
    Viable G w ℓ ↔ (⨆ n, need G n w) ≤ (ℓ : ℝ≥0∞) := by
  rw [viable_iff_keeps, iSup_le_iff]
  exact forall_congr' fun n => keeps_iff_need G n w ℓ

/-- A *continuation allowance in worst-case form*: `c w` is an allowance for all the rounds after `w`. Wherever it is
finite, some action on the menu with an admitted outcome has its round's hazard plus the allowance at every admitted
outcome within `c w`. This is the allowance of `Veil.Continuation` (`IsAllowance`) with the expectation over the
round's outcomes replaced by the worst case, the ledger's form (Section 5), and without a horizon index. -/
def IsWorstAllowance (G : LedgerGame W A) (c : W → ℝ≥0∞) : Prop :=
  ∀ w, c w ≠ ⊤ → ∃ a ∈ G.acts w, (G.next w a).Nonempty ∧
    ∀ w' ∈ G.next w a, (G.hazard w a : ℝ≥0∞) + c w' ≤ c w

/-- (helper) The first half of `need_least_allowance`, proved before `viable_iff_allowance` uses it. -/
theorem need_is_allowance (G : LedgerGame W A) : IsWorstAllowance G (fun w => ⨆ n, need G n w) := by
  intro w hne
  obtain ⟨ℓ, hcoe⟩ : ∃ ℓ : ℝ≥0, (ℓ : ℝ≥0∞) = ⨆ n, need G n w := ⟨_, ENNReal.coe_toNNReal hne⟩
  have hv : Viable G w ℓ := (viable_iff_need G w ℓ).mpr hcoe.ge
  obtain ⟨a, ha, hout, hle, hnext⟩ := viable_sustains G w ℓ hv
  refine ⟨a, ha, hout, fun w' hw' => ?_⟩
  show (G.hazard w a : ℝ≥0∞) + (⨆ n, need G n w') ≤ ⨆ n, need G n w
  rw [← hcoe]
  exact (add_le_iff _ _ _).mpr ⟨hle, (viable_iff_need G w' _).mp (hnext w' hw')⟩

/-- **An allowance certifies viability, exactly (A6).** A ledger state is viable exactly when some continuation
allowance in worst-case form is within what remains there. -/
theorem viable_iff_allowance (G : LedgerGame W A) (w : W) (ℓ : ℝ≥0) :
    Viable G w ℓ ↔ ∃ c, IsWorstAllowance G c ∧ c w ≤ (ℓ : ℝ≥0∞) := by
  constructor
  · intro hv
    exact ⟨_, need_is_allowance G, (viable_iff_need G w ℓ).mp hv⟩
  · rintro ⟨c, hc, hcw⟩
    refine ⟨fun w ℓ => c w ≤ (ℓ : ℝ≥0∞), fun w ℓ hw => ?_, hcw⟩
    have hw' : c w ≤ (ℓ : ℝ≥0∞) := hw
    have hne : c w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hw'
    obtain ⟨a, ha, hout, hle⟩ := hc w hne
    obtain ⟨w₀, hw₀⟩ := hout
    refine ⟨a, ha, ⟨w₀, hw₀⟩, ((add_le_iff _ _ _).mp ((hle w₀ hw₀).trans hw')).1, fun w' hw'' => ?_⟩
    exact ((add_le_iff _ _ _).mp ((hle w' hw'').trans hw')).2

/-- **The least allowance (A7).** `fun w => ⨆ n, need G n w` is a continuation allowance in worst-case form, and it
lies below every other one. -/
theorem need_least_allowance (G : LedgerGame W A) :
    IsWorstAllowance G (fun w => ⨆ n, need G n w) ∧
      ∀ c, IsWorstAllowance G c → ∀ w, (⨆ n, need G n w) ≤ c w := by
  refine ⟨need_is_allowance G, fun c hc w => iSup_le fun n => ?_⟩
  induction n generalizing w with
  | zero =>
    rw [need_zero]
    exact zero_le
  | succ n ih =>
    by_cases hne : c w = ⊤
    · rw [hne]
      exact le_top
    · obtain ⟨a, ha, hout, hle⟩ := hc w hne
      rw [need_succ]
      refine le_trans (Finset.inf_le ha) ?_
      simp only [ite_eq_left hout]
      obtain ⟨w₀, hw₀, heq⟩ := Finset.exists_mem_eq_sup (G.next w a) hout c
      calc (G.hazard w a : ℝ≥0∞) + (G.next w a).sup (need G n)
          ≤ (G.hazard w a : ℝ≥0∞) + (G.next w a).sup c :=
            add_le_add le_rfl (Finset.sup_mono_fun fun w' _ => ih w')
        _ = (G.hazard w a : ℝ≥0∞) + c w₀ := by rw [heq]
        _ ≤ c w := hle w₀ hw₀

/-- (helper) The ledger states a play reaches from `(w₀, ℓ₀)` when the controller chooses by `σ`, on the world states
seen before (newest first), the current world state and what remains: `Reached G σ w₀ ℓ₀ h w ℓ` says that,
after the earlier world states `h`, the play can be at `w` with `ℓ` left, whichever admitted outcomes followed. -/
inductive Reached (G : LedgerGame W A) (σ : List W → W → ℝ≥0 → A) (w₀ : W) (ℓ₀ : ℝ≥0) :
    List W → W → ℝ≥0 → Prop
  | start : Reached G σ w₀ ℓ₀ [] w₀ ℓ₀
  | step {h : List W} {w : W} {ℓ : ℝ≥0} (w' : W) :
      Reached G σ w₀ ℓ₀ h w ℓ → w' ∈ G.next w (σ h w ℓ) →
        Reached G σ w₀ ℓ₀ (w :: h) w' (ℓ - G.hazard w (σ h w ℓ))

/-- (helper) **Viable is the paper's definition (Proposition 5.3).** A ledger state is viable exactly when some way of
choosing, round after round and on what has been seen, keeps every future round's hazard within what then remains,
whatever admitted state follows: at every state the play can reach, the action chosen is on the menu, has an admitted
outcome, and its hazard fits. -/
theorem viable_iff_strategy (G : LedgerGame W A) (w₀ : W) (ℓ₀ : ℝ≥0) :
    Viable G w₀ ℓ₀ ↔ ∃ σ : List W → W → ℝ≥0 → A, ∀ h w ℓ, Reached G σ w₀ ℓ₀ h w ℓ →
      σ h w ℓ ∈ G.acts w ∧ (G.next w (σ h w ℓ)).Nonempty ∧ G.hazard w (σ h w ℓ) ≤ ℓ := by
  constructor
  · intro hv
    obtain ⟨a₀, -⟩ := viable_sustains G w₀ ℓ₀ hv
    have hch : ∀ w ℓ, Viable G w ℓ → ∃ a, a ∈ G.acts w ∧ (G.next w a).Nonempty ∧ G.hazard w a ≤ ℓ ∧
        ∀ w' ∈ G.next w a, Viable G w' (ℓ - G.hazard w a) := fun w ℓ hw => viable_sustains G w ℓ hw
    let σ : List W → W → ℝ≥0 → A := fun _ w ℓ => if hw : Viable G w ℓ then (hch w ℓ hw).choose else a₀
    have hσ : ∀ w ℓ (hw : Viable G w ℓ) (h : List W), σ h w ℓ = (hch w ℓ hw).choose :=
      fun w ℓ hw _ => dite_eq_left hw
    have hinv : ∀ h w ℓ, Reached G σ w₀ ℓ₀ h w ℓ → Viable G w ℓ := by
      intro h w ℓ hR
      induction hR with
      | start => exact hv
      | step w' _ hw' ih =>
        simp only [hσ _ _ ih] at hw' ⊢
        exact (hch _ _ ih).choose_spec.2.2.2 w' hw'
    refine ⟨σ, fun h w ℓ hR => ?_⟩
    have hw := hinv h w ℓ hR
    rw [hσ w ℓ hw h]
    exact ⟨(hch w ℓ hw).choose_spec.1, (hch w ℓ hw).choose_spec.2.1, (hch w ℓ hw).choose_spec.2.2.1⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨fun w ℓ => ∃ h, Reached G σ w₀ ℓ₀ h w ℓ, ?_, ⟨[], Reached.start⟩⟩
    rintro w ℓ ⟨h, hR⟩
    obtain ⟨h1, h2, h3⟩ := hσ h w ℓ hR
    exact ⟨σ h w ℓ, h1, h2, h3, fun w' hw' => ⟨w :: h, Reached.step w' hR hw'⟩⟩

/-- (helper) `preserves_iff` without `hout`: with no admitted outcome both sides read `hazard ≤ ℓ`. -/
theorem preserves_iff_weak (G : LedgerGame W A) (w : W) (ℓ : ℝ≥0) (a : A) :
    (G.hazard w a ≤ ℓ ∧ ∀ w' ∈ G.next w a, Viable G w' (ℓ - G.hazard w a)) ↔
      (G.hazard w a : ℝ≥0∞) + (G.next w a).sup (fun w' => ⨆ n, need G n w') ≤ (ℓ : ℝ≥0∞) := by
  rw [add_le_iff, Finset.sup_le_iff]
  exact and_congr_right fun _ => forall₂_congr fun w' _ => viable_iff_need G w' _

/-- **Which actions keep the state viable (A8).** An action with an admitted outcome has its hazard within what
remains and leaves every admitted outcome viable after the debit exactly when its hazard plus the least allowance
needed after its worst admitted outcome is within what remains. The round's own check, `hazard ≤ ℓ`, is the first
term alone. -/
theorem preserves_iff (G : LedgerGame W A) (w : W) (ℓ : ℝ≥0) (a : A) (hout : (G.next w a).Nonempty) :
    (G.hazard w a ≤ ℓ ∧ ∀ w' ∈ G.next w a, Viable G w' (ℓ - G.hazard w a)) ↔
      (G.hazard w a : ℝ≥0∞) + (G.next w a).sup (fun w' => ⨆ n, need G n w') ≤ (ℓ : ℝ≥0∞) := by
  exact preserves_iff_weak G w ℓ a

/-- **A free pause makes every state viable (A9).** Let `Z` be a set of world states at each of which some action on
the menu has an admitted outcome, certified hazard `0`, and only outcomes in `Z`. Then every state of `Z` is viable
with any allowance, `0` included. In veil the empty allocation is such an action whenever nothing issued earlier still
carries hazard, so the first position can be lost only through effects that outlast their round. -/
theorem free_pause_viable (G : LedgerGame W A) (Z : W → Prop)
    (hZ : ∀ w, Z w → ∃ a ∈ G.acts w, (G.next w a).Nonempty ∧ G.hazard w a = 0 ∧ ∀ w' ∈ G.next w a, Z w') :
    ∀ w, Z w → ∀ ℓ, Viable G w ℓ := by
  intro w hw ℓ
  refine ⟨fun w _ => Z w, fun w' ℓ' hw' => ?_, hw⟩
  obtain ⟨a, ha, hout, h0, hZ'⟩ := hZ w' hw'
  refine ⟨a, ha, hout, ?_, fun w'' hw'' => hZ' w'' hw''⟩
  rw [h0]
  exact zero_le

/-- (helper) A one-state game whose only action has hazard `0` and no admitted outcome. -/
def deadGame : LedgerGame Unit Unit where
  acts _ := {()}
  next _ _ := ∅
  hazard _ _ := 0

/-- (helper) In `free_pause_viable` the admitted outcome is needed: in `deadGame` the premise without it holds
for `Z` = every state (the action is on the menu, its hazard is `0`, all its outcomes are in `Z`), yet `((), 0)` is
not viable. -/
theorem free_pause_needs_out :
    (∀ w : Unit, ∃ a ∈ deadGame.acts w, deadGame.hazard w a = 0 ∧
      ∀ w' ∈ deadGame.next w a, True) ∧ ¬ Viable deadGame () 0 := by
  refine ⟨fun w => ⟨(), Finset.mem_singleton_self _, rfl, fun _ _ => trivial⟩, ?_⟩
  rintro ⟨S, hS, h0⟩
  obtain ⟨a, _, hout, _⟩ := hS () 0 h0
  simp [deadGame] at hout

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

/-- (helper) `addSched` with nothing outstanding. -/
theorem addSched_nil_left (d : List ℝ≥0) : addSched [] d = d := rfl

/-- (helper) `addSched` with nothing new. -/
theorem addSched_cons_nil (x : ℝ≥0) (r : List ℝ≥0) : addSched (x :: r) [] = x :: r := rfl

/-- (helper) `addSched` round by round. -/
theorem addSched_cons_cons (x y : ℝ≥0) (r d : List ℝ≥0) :
    addSched (x :: r) (y :: d) = (x + y) :: addSched r d := rfl

/-- (helper) `addSched` with nothing new, for every schedule. -/
theorem addSched_nil_right (r : List ℝ≥0) : addSched r [] = r := by
  cases r <;> rfl

/-- (helper) Reaches add. -/
theorem addSched_sum (r d : List ℝ≥0) : (addSched r d).sum = r.sum + d.sum := by
  induction r generalizing d with
  | nil =>
    rw [addSched_nil_left]
    simp
  | cons x r ih =>
    cases d with
    | nil =>
      rw [addSched_cons_nil]
      simp
    | cons y d =>
      rw [addSched_cons_cons, List.sum_cons, List.sum_cons, List.sum_cons, ih]
      ring

/-- (helper) A schedule is its first round plus the rest. -/
theorem headD_add_tail_sum (s : List ℝ≥0) : s.headD 0 + s.tail.sum = s.sum := by
  cases s with
  | nil =>
    show (0 : ℝ≥0) + ([] : List ℝ≥0).sum = ([] : List ℝ≥0).sum
    rw [List.sum_nil, add_zero]
  | cons x s =>
    show x + s.sum = (x :: s).sum
    rw [List.sum_cons]

/-- (helper) The first `n + 1` rounds of a schedule: the first round plus the next `n`. -/
theorem take_succ_sum (s : List ℝ≥0) (n : ℕ) : (s.take (n + 1)).sum = s.headD 0 + (s.tail.take n).sum := by
  cases s with
  | nil =>
    show ([] : List ℝ≥0).sum = (0 : ℝ≥0) + (([] : List ℝ≥0).take n).sum
    rw [List.take_nil, List.sum_nil, add_zero]
  | cons x s =>
    show (x :: s.take n).sum = x + (s.take n).sum
    rw [List.sum_cons]

/-- (helper) Adding a schedule never lowers what the first `n` rounds carry. -/
theorem take_sum_le : ∀ (r d : List ℝ≥0) (n : ℕ), (r.take n).sum ≤ ((addSched r d).take n).sum := by
  intro r
  induction r with
  | nil =>
    intro d n
    simp
  | cons x r ih =>
    intro d n
    cases d with
    | nil => rw [addSched_cons_nil]
    | cons y d =>
      cases n with
      | zero => simp
      | succ n =>
        rw [addSched_cons_cons]
        simp only [List.take_succ_cons, List.sum_cons]
        exact add_le_add le_self_add (ih d n)

/-- (helper) The direction of `commit_viable_iff` that needs no pause: in a viable state, what the decisions already
issued carry in the next `n` rounds fits in what remains, whatever the menus. -/
theorem commit_take_le (menu : List ℝ≥0 → Finset (List ℝ≥0)) :
    ∀ (n : ℕ) (r : List ℝ≥0) (ℓ : ℝ≥0), Viable (commitGame menu) r ℓ → (r.take n).sum ≤ ℓ := by
  intro n
  induction n with
  | zero =>
    intro r ℓ _
    simp
  | succ n ih =>
    intro r ℓ hv
    obtain ⟨d, _, _, hle, hnext⟩ := viable_sustains _ r ℓ hv
    have hle' : (addSched r d).headD 0 ≤ ℓ := hle
    have h1 : (((addSched r d).tail).take n).sum ≤ ℓ - (addSched r d).headD 0 :=
      ih _ _ (hnext (addSched r d).tail (Finset.mem_singleton_self _))
    calc (r.take (n + 1)).sum ≤ ((addSched r d).take (n + 1)).sum := take_sum_le r d (n + 1)
      _ = (addSched r d).headD 0 + (((addSched r d).tail).take n).sum := take_succ_sum _ n
      _ ≤ (addSched r d).headD 0 + (ℓ - (addSched r d).headD 0) := add_le_add le_rfl h1
      _ = ℓ := add_tsub_cancel_of_le hle'

/-- **With the pause on every menu, the kernel is the outstanding reach (B1).** If every menu contains the pause, a
ledger state `(r, ℓ)` is viable exactly when the hazards the decisions already issued will carry, summed over their
terms, are within what remains. -/
theorem commit_viable_iff (menu : List ℝ≥0 → Finset (List ℝ≥0)) (hpause : ∀ r, ([] : List ℝ≥0) ∈ menu r)
    (r : List ℝ≥0) (ℓ : ℝ≥0) :
    Viable (commitGame menu) r ℓ ↔ r.sum ≤ ℓ := by
  constructor
  · intro hv
    simpa using commit_take_le menu r.length r ℓ hv
  · intro hsum
    refine ⟨fun r ℓ => r.sum ≤ ℓ, fun r ℓ hr => ?_, hsum⟩
    have hr' : r.sum ≤ ℓ := hr
    refine ⟨[], hpause r, Finset.singleton_nonempty _, ?_, fun r' hr'' => ?_⟩
    · show (addSched r []).headD 0 ≤ ℓ
      rw [addSched_nil_right]
      exact le_trans (by rw [← headD_add_tail_sum r]; exact le_self_add) hr'
    · rw [Finset.mem_singleton.mp hr'']
      show ((addSched r []).tail).sum ≤ ℓ - (addSched r []).headD 0
      rw [addSched_nil_right]
      exact le_tsub_of_add_le_left (by rw [headD_add_tail_sum]; exact hr')

/-- (helper) In `commit_viable_iff` (and so in `admit_viable_iff`) the pause is needed: with empty menus, `[]` with
nothing left has reach `0 ≤ 0`, yet it is not viable. -/
theorem commit_needs_pause :
    ([] : List ℝ≥0).sum ≤ 0 ∧ ¬ Viable (commitGame (fun _ => ∅)) [] 0 := by
  refine ⟨by simp, ?_⟩
  rintro ⟨S, hS, h0⟩
  obtain ⟨d, hd, -⟩ := hS [] 0 h0
  simp [commitGame] at hd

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
  have hv : ∀ ℓ', Viable (commitGame menu) (addSched r d).tail ℓ' ↔ ((addSched r d).tail).sum ≤ ℓ' :=
    fun ℓ' => commit_viable_iff menu hpause _ ℓ'
  have hsum : (addSched r d).headD 0 + ((addSched r d).tail).sum = r.sum + d.sum := by
    rw [headD_add_tail_sum, addSched_sum]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (addSched r d).headD 0 ≤ ℓ := h1
    have h3 : ((addSched r d).tail).sum ≤ ℓ - (addSched r d).headD 0 :=
      (hv _).mp (h2 _ (Finset.mem_singleton_self _))
    rw [← hsum]
    calc (addSched r d).headD 0 + ((addSched r d).tail).sum
        ≤ (addSched r d).headD 0 + (ℓ - (addSched r d).headD 0) := add_le_add le_rfl h3
      _ = ℓ := add_tsub_cancel_of_le h1'
  · intro h
    rw [← hsum] at h
    refine ⟨le_trans le_self_add h, fun r' hr' => ?_⟩
    rw [Finset.mem_singleton.mp hr']
    exact (hv _).mpr (le_tsub_of_add_le_left h)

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
  have hp : ∀ r, ([] : List ℝ≥0) ∈ upgradeMenu r := fun _ => Finset.mem_insert_self _ _
  have hle : (1 / 25 : ℝ≥0) ≤ 1 / 10 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  refine ⟨(commit_viable_iff upgradeMenu hp [] _).mpr (by simp), hle, rfl, ?_⟩
  rw [commit_viable_iff upgradeMenu hp]
  intro h
  simp only [List.sum_cons, List.sum_nil, add_zero] at h
  have h2 := (le_tsub_iff_right (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)).mp h
  rw [← NNReal.coe_le_coe] at h2
  push_cast at h2
  norm_num at h2

/-- **Losing the controller leaves the first position intact (B4).** When the controller is lost, no new decision
issues: the menu is the pause alone. Then `(r, ℓ)` stays within the ledger for ever exactly when `r.sum ≤ ℓ`, which is
the invariant the admission test of `admit_viable_iff` keeps. Decisions already issued run to their terms inside what
was reserved for them. -/
theorem pause_only_viable_iff (r : List ℝ≥0) (ℓ : ℝ≥0) :
    Viable (commitGame (fun _ => {[]})) r ℓ ↔ r.sum ≤ ℓ := by
  exact commit_viable_iff (fun _ => {[]}) (fun _ => Finset.mem_singleton_self _) r ℓ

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
  have hsum : ∀ (s : Finset B) (t : ℕ), (credentialSched s κ t).sum = t * s.sup κ := fun s t => by
    simp [credentialSched, List.sum_replicate, nsmul_eq_mul]
  refine ⟨hsum scope term, ?_⟩
  rw [hsum, hsum]
  exact mul_le_mul (Nat.cast_le.mpr ht) (Finset.sup_mono hs) (zero_le) (zero_le)

variable {α : Type} [Fintype α]

/-- **A wider definition of harm has at least the chance (C2).** In the model of `Veil.Ledger`, if every round that
harms under `harm` also harms under `harm'`, then from every history the chance of a harm within `n` rounds under
`harm` is at most that under `harm'`. A bound proved for a definition fixed in advance therefore covers every narrower
definition, and a change of the rules that only widens the definition keeps every promise made under the old one. -/
theorem harmWithin_mono (P : Process α) (harm harm' : List α → α → Bool)
    (hsub : ∀ h x, harm h x = true → harm' h x = true) :
    ∀ n h, harmWithin P harm n h ≤ harmWithin P harm' n h := by
  intro n
  induction n with
  | zero =>
    intro h
    simp [harmWithin]
  | succ n ih =>
    intro h
    show ∑ x, P.law h x * (if harm h x then 1 else harmWithin P harm n (x :: h)) ≤
      ∑ x, P.law h x * (if harm' h x then 1 else harmWithin P harm' n (x :: h))
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg h x)
    by_cases hx : harm h x = true
    · rw [ite_eq_left hx, ite_eq_left (hsub h x hx)]
    · rw [ite_eq_right hx]
      by_cases hx' : harm' h x = true
      · rw [ite_eq_left hx']
        exact harmWithin_le_one P harm n (x :: h)
      · rw [ite_eq_right hx']
        exact ih (x :: h)

/-- **A definition the governed may narrow certifies nothing (C3).** Under the empty definition of harm, the cover and
spend premises of `Veil.ledger` hold with no allowance at all, for every process and every certificate event: a ledger
whose definition of harm can be changed by those it governs bounds nothing about the harm the hard constraint names. -/
theorem empty_harm_premises (P : Process α) (G : List α → Bool) :
    (∀ h, Reach P h → G h = true → harmNext P (fun _ _ => false) h ≤ 0) ∧
      (∀ h, Reach P h → G h = true → (0 : ℝ) ≤ remaining 0 (fun _ => 0) h) := by
  have hrem : ∀ h : List α, remaining (0 : ℝ) (fun _ => (0 : ℝ)) h = 0 := by
    intro h
    induction h with
    | nil => rfl
    | cons x h ih =>
      show remaining (0 : ℝ) (fun _ => (0 : ℝ)) h - 0 = 0
      rw [ih, sub_zero]
  refine ⟨fun h _ _ => ?_, fun h _ _ => (hrem h).ge⟩
  simp [harmNext]

/-- **What the narrowed definition hides (C4).** There is a process on two outcomes in which a harm under the fixed
definition (the outcome `true`) occurs in the first round with chance `1`, while under the empty definition the chance
is `0`: the premises of C3 hold there with no allowance. -/
theorem narrowing_hides :
    ∃ P : Process Bool, harmWithin P (fun _ x => x) 1 [] = 1 ∧ harmWithin P (fun _ _ => false) 1 [] = 0 := by
  refine ⟨⟨fun _ x => if x then 1 else 0, fun _ x => by cases x <;> simp, fun _ => by simp⟩, ?_, ?_⟩
  · simp [harmWithin]
  · simp [harmWithin]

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

/-- (helper) The allotment of the round after history `h`: the certified hazard of the action taken there, as a real
number. -/
def allot (G : LedgerGame W A) (st : List α → W) (act : List α → A) (h : List α) : ℝ :=
  (G.hazard (st h) (act h) : ℝ)

/-- (helper) The certificate event made prefix-closed: it holds at a history when the certificate holds there and at
every earlier history. -/
def allPrefix (cert : List α → Bool) : List α → Bool
  | [] => cert []
  | x :: h => cert (x :: h) && allPrefix cert h

/-- (helper) Where the prefix-closed event holds, so does the certificate. -/
theorem allPrefix_cert (cert : List α → Bool) (h : List α) (hh : allPrefix cert h = true) :
    cert h = true := by
  cases h with
  | nil => exact hh
  | cons x h =>
    simp only [allPrefix, Bool.and_eq_true] at hh
    exact hh.1

/-- (helper) Where the prefix-closed event holds, its chance of failing within `n` rounds is that of the certificate:
both count the first failure. -/
theorem failWithin_allPrefix (P : Process α) (cert : List α → Bool) :
    ∀ n h, allPrefix cert h = true →
      failWithin P (allPrefix cert) n h = failWithin P cert n h := by
  intro n
  induction n with
  | zero =>
    intro h _
    rfl
  | succ n ih =>
    intro h hh
    show ∑ x, P.law h x * (if allPrefix cert (x :: h) then
        failWithin P (allPrefix cert) n (x :: h) else 1) =
      ∑ x, P.law h x * (if cert (x :: h) then failWithin P cert n (x :: h) else 1)
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : allPrefix cert (x :: h) = cert (x :: h) := by
      simp [allPrefix, hh]
    by_cases hc : cert (x :: h) = true
    · have hx' : allPrefix cert (x :: h) = true := hx.trans hc
      rw [ite_eq_left hx', ite_eq_left hc, ih (x :: h) hx']
    · have hx' : ¬ allPrefix cert (x :: h) = true := by
        rw [hx]
        exact hc
      rw [ite_eq_right hx', ite_eq_right hc]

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
  have inv : ∀ h, Reach P h → allPrefix cert h = true →
      Viable G (st h) (gameLedger G st act ℓ₀ h) ∧
        remaining (ℓ₀ : ℝ) (allot G st act) h = (gameLedger G st act ℓ₀ h : ℝ) := by
    intro h
    induction h with
    | nil =>
      intro _ _
      exact ⟨hstart, rfl⟩
    | cons x h ih =>
      intro hr hp
      have hp' : cert (x :: h) = true ∧ allPrefix cert h = true := by
        simpa only [allPrefix, Bool.and_eq_true] using hp
      obtain ⟨hv, hrem⟩ := ih hr.1 hp'.2
      obtain ⟨hle, hnext⟩ := hkeep h hr.1 (allPrefix_cert cert h hp'.2) hv
      refine ⟨hnext _ (hadmit h x hr hp'.1), ?_⟩
      calc remaining (ℓ₀ : ℝ) (allot G st act) (x :: h)
          = remaining (ℓ₀ : ℝ) (allot G st act) h - (G.hazard (st h) (act h) : ℝ) := rfl
        _ = (gameLedger G st act ℓ₀ h : ℝ) - (G.hazard (st h) (act h) : ℝ) := by rw [hrem]
        _ = ((gameLedger G st act ℓ₀ h - G.hazard (st h) (act h) : ℝ≥0) : ℝ) :=
            (NNReal.coe_sub hle).symm
        _ = (gameLedger G st act ℓ₀ (x :: h) : ℝ) := rfl
  have hstart' : allPrefix cert [] = true := hcert
  have hmain := ledger_root P harm (allPrefix cert) (ℓ₀ : ℝ) (allot G st act)
    (fun h hr hh => hcover h hr (allPrefix_cert cert h hh))
    (fun h hr hh => by
      obtain ⟨hv, hrem⟩ := inv h hr hh
      rw [hrem]
      exact NNReal.coe_le_coe.mpr (hkeep h hr (allPrefix_cert cert h hh) hv).1)
    hstart' T
  rwa [failWithin_allPrefix P cert T [] hstart'] at hmain

/-! ## D. Quorums that survive the loss of seats -/

/-- (helper) `live_after_loss` without `hX` and `hC`: lost seats and coalition seats outside `range N` only help. -/
theorem live_after_loss_weak (N Q x f : ℕ) (X C : Finset ℕ) (hx : X.card ≤ x) (hf : C.card ≤ f)
    (hQ : Q + x + f ≤ N) : Q ≤ (Finset.range N \ (X ∪ C)).card := by
  have h1 : (X ∪ C).card ≤ x + f := (Finset.card_union_le X C).trans (add_le_add hx hf)
  have h2 : (Finset.range N).card - (X ∪ C).card ≤ (Finset.range N \ (X ∪ C)).card :=
    Finset.le_card_sdiff _ _
  rw [Finset.card_range] at h2
  omega

/-- **Live after losing seats (D1).** Seats are the numbers below `N`; a function acts when `Q` seats approve. If any
`x` seats are lost (they approve nothing) and a coalition of `f` seats withholds, at least `Q` seats outside both
remain whenever `Q + x + f ≤ N`. -/
theorem live_after_loss (N Q x f : ℕ) (X C : Finset ℕ) (hX : X ⊆ Finset.range N) (hC : C ⊆ Finset.range N)
    (hx : X.card ≤ x) (hf : C.card ≤ f) (hQ : Q + x + f ≤ N) :
    Q ≤ (Finset.range N \ (X ∪ C)).card := by
  exact live_after_loss_weak N Q x f X C hx hf hQ

/-- **And no smaller margin is enough (D2).** If `x + f ≤ N < Q + x + f`, some `x` lost seats and some coalition of
`f` seats, all below `N` and disjoint, leave fewer than `Q`. -/
theorem dead_after_loss (N Q x f : ℕ) (hxf : x + f ≤ N) (hQ : N < Q + x + f) :
    ∃ X C : Finset ℕ, X ⊆ Finset.range N ∧ C ⊆ Finset.range N ∧ Disjoint X C ∧ X.card = x ∧ C.card = f ∧
      (Finset.range N \ (X ∪ C)).card < Q := by
  refine ⟨Finset.range x, Finset.Ico x (x + f), ?_, ?_, ?_, Finset.card_range x, ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_range] at hi ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
    omega
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_range, Finset.mem_Ico] at hi hi'
    omega
  · rw [Nat.card_Ico]
    omega
  · have hset : Finset.range N \ (Finset.range x ∪ Finset.Ico x (x + f)) = Finset.Ico (x + f) N := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        by_contra h3
        apply h2
        rcases Nat.lt_or_ge i x with h4 | h4
        · exact Or.inl h4
        · exact Or.inr ⟨h4, by omega⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun h3 => ?_⟩
        rcases h3 with h4 | ⟨h4, h5⟩
        · omega
        · omega
    rw [hset, Nat.card_Ico]
    omega

/-- **Safe against `f` captured seats and live after losing any `x` (D3).** Some quorum `Q ≤ N` both keeps a
coalition of `f` seats from making two conflicting entries pass (`f + N < 2Q`, the premise of
`Veil.quorum_two_share`) and still reaches `Q` approvals after any `x` seats are lost and the coalition withholds
(`Q + x + f ≤ N`) exactly when `3f + 2x + 1 ≤ N`. -/
theorem quorum_loss_exists_iff (N f x : ℕ) :
    (∃ Q, Q ≤ N ∧ f + N < 2 * Q ∧ Q + x + f ≤ N) ↔ 3 * f + 2 * x + 1 ≤ N := by
  constructor
  · rintro ⟨Q, _, h1, h2⟩
    omega
  · intro h
    exact ⟨N - f - x, by omega, by omega, by omega⟩

/-- **The quorum `N − f − x` attains it (D4).** -/
theorem quorum_loss_attains (N f x : ℕ) (h : 3 * f + 2 * x + 1 ≤ N) :
    N - f - x ≤ N ∧ f + N < 2 * (N - f - x) ∧ (N - f - x) + x + f ≤ N := by
  exact ⟨by omega, by omega, by omega⟩

/-- **With no seat lost it is Proposition 13.4 (D5).** For `Q ≤ N`, the two conditions of `quorum_loss_exists_iff`
with `x = 0` hold exactly when the harmful level of Proposition 13.4, `Veil.harmfulLevel N Q`, is at least `f + 1`. -/
theorem no_loss_harmful_level (N Q f : ℕ) (hQ : Q ≤ N) :
    (f + N < 2 * Q ∧ Q + 0 + f ≤ N) ↔ f + 1 ≤ harmfulLevel N Q := by
  unfold harmfulLevel
  rw [le_min_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, by omega⟩

/-- (helper) In `no_loss_harmful_level` the premise `Q ≤ N` is needed: at `N = 0`, `Q = 1`, `f = 0` the left side
fails and the right side holds. -/
theorem no_loss_needs_hQ :
    ¬ ((0 + 0 < 2 * 1 ∧ 1 + 0 + 0 ≤ 0) ↔ 0 + 1 ≤ harmfulLevel 0 1) := by
  unfold harmfulLevel
  decide

end

end Veil.Viability
