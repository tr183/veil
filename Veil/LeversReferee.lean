/-
veil: additions to the levers and to the zero record (Propositions 5.4, 7.10, 8.3 and 14.8). PROOFS, 4 December 2026.
The definitions and statements are those of statements/LeversReferee_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Each statement here adds to, and none replaces, a statement of `Veil.Levers` or `Veil.Evidence`: A. Proposition 5.4,
part 3 (`Veil.Levers.local_check_insufficient`): the witness is also required to give the committed state an eligible
action at no hazard, and a next state, the lost one, under every action; and every way of going on from the committed
state is shown to pass through the lost state. B. Proposition 7.10(c) (`Veil.Levers.hold_top_moment`): the premise "the
same weight for every plant" is derived from exchangeability of the plants, and the last sentence of (c), the bound
divided by `P + 1`, is stated. C. Proposition 14.8 (`Veil.Levers.screening_le`): the product step on a finite outcome
space, where the pass chance is the one given compromise; and a control in which the unconditional pass rate is put in
its place. D. Proposition 8.3(a) (`Veil.Evidence.zero_record_bound_records`): the same rule read on draws that share one
cause certifies `1 - δ` and not `1 - δ ^ (1 / N)`: the count `N` is of independent draws.
`restrict` is word for word `Veil.Levers.restrict`; this module repeats it so that it stands alone. `LedgerGame`,
`Sustains` and `Viable` are those of `Veil.Viability`.
-/
import Mathlib
import Veil.Viability

open scoped BigOperators NNReal

namespace Veil.LeversReferee
noncomputable section

open Classical
open Finset

open Veil.Viability (LedgerGame Sustains Viable)

/-! ## A. A step judged on its round alone (Proposition 5.4, part 3) -/

variable {W A : Type}

/-- The game `G` held to a condition `C` on the public state: an action stays on the menu at `w` only if every admitted
next state, and every state `mid` says the round passes through on its way there, meets `C`. (Word for word
`Veil.Levers.restrict`.) -/
def restrict (G : LedgerGame W A) (C : W → Prop) (mid : W → A → W → Finset W) : LedgerGame W A where
  acts w := (G.acts w).filter (fun a => ∀ w' ∈ G.next w a, C w' ∧ ∀ x ∈ mid w a w', C x)
  next := G.next
  hazard := G.hazard

/-- **A step judged on its round alone can lose recovery, with the loss forced (Proposition 5.4, part 3).** There is
a game with three public states, ready (`0`), committed (`1`) and lost (`2`), and two actions, hold (`false`) and
commit (`true`), in which:
* commit at ready is eligible and passes the round's own check: it is on the menu restricted to `C` = "not lost", its
  one next state is committed, and its hazard `0` is within the allowance `0`;
* at committed both actions are eligible at no hazard, and each has exactly one next state, the lost one: the unsafe
  successor is available and cannot be avoided;
* ready is viable in the restricted game (by holding) and committed is not;
* in the game itself every set of ledger states that sustains itself and holds committed, with allowance `0`, holds
  lost: every way of going on from committed passes through the lost state at the next round. -/
theorem local_check_insufficient_forced :
    ∃ G : LedgerGame (Fin 3) Bool,
      (G.next 0 true = {1}) ∧ (G.next 0 false = {0}) ∧
      true ∈ (restrict G (fun w => w ≠ 2) (fun _ _ _ => ∅)).acts 0 ∧ G.hazard 0 true = 0 ∧
      (∀ a, a ∈ G.acts 1) ∧ (∀ a, G.hazard 1 a = 0) ∧ (∀ a, G.next 1 a = {2}) ∧
      Viable (restrict G (fun w => w ≠ 2) (fun _ _ _ => ∅)) 0 0 ∧
      ¬ Viable (restrict G (fun w => w ≠ 2) (fun _ _ _ => ∅)) 1 0 ∧
      (∀ S : Fin 3 → ℝ≥0 → Prop, Sustains G S → S 1 0 → S 2 0) := by
  refine ⟨⟨fun _ => Finset.univ, fun w a => if w = 0 then (if a then {1} else {0}) else {2}, fun _ _ => 0⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [restrict]
  · rfl
  · intro a; simp
  · intro a; rfl
  · intro a; simp
  · refine ⟨fun w _ => w = 0, ?_, rfl⟩
    rintro w ℓ rfl
    refine ⟨false, ?_, ?_, ?_, ?_⟩
    · simp [restrict]
    · simp [restrict]
    · simp [restrict]
    · intro w' hw'
      simpa [restrict] using hw'
  · rintro ⟨S, hS, h1⟩
    obtain ⟨a, ha, -⟩ := hS 1 0 h1
    simp [restrict] at ha
  · intro S hS h1
    obtain ⟨a, -, -, -, hn⟩ := hS 1 0 h1
    simpa using hn 2 (by simp)

/-- **Without a next state the witness shows nothing (control).** A game in which no action at committed has any
next state meets every conjunct of `Veil.Levers.local_check_insufficient` (version 2), although nothing ever reaches
the lost state from committed: there, "every next state is lost" holds emptily and committed is not viable because it
is a dead end. So the conjuncts added in `local_check_insufficient_forced` are needed. -/
theorem local_check_v2_met_by_dead_end :
    ∃ G : LedgerGame (Fin 3) Bool,
      (∀ a, ∀ w' ∈ G.next 1 a, w' = 2) ∧ (G.next 0 true = {1}) ∧ (G.next 0 false = {0}) ∧
      true ∈ (restrict G (fun w => w ≠ 2) (fun _ _ _ => ∅)).acts 0 ∧ G.hazard 0 true = 0 ∧
      Viable (restrict G (fun w => w ≠ 2) (fun _ _ _ => ∅)) 0 0 ∧
      ¬ Viable (restrict G (fun w => w ≠ 2) (fun _ _ _ => ∅)) 1 0 ∧
      (∀ a, G.next 1 a = ∅) := by
  refine ⟨⟨fun _ => Finset.univ, fun w a => if w = 0 then (if a then {1} else {0}) else ∅, fun _ _ => 0⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a w' hw'; simp at hw'
  · simp
  · simp
  · simp [restrict]
  · rfl
  · refine ⟨fun w _ => w = 0, ?_, rfl⟩
    rintro w ℓ rfl
    refine ⟨false, ?_, ?_, ?_, ?_⟩
    · simp [restrict]
    · simp [restrict]
    · simp [restrict]
    · intro w' hw'
      simpa [restrict] using hw'
  · rintro ⟨S, hS, h1⟩
    obtain ⟨a, -, hne, -⟩ := hS 1 0 h1
    simp [restrict] at hne
  · intro a; simp

/-! ## B. The top moment under a hold (Proposition 7.10(c)) -/

variable {Ω : Type} [Fintype Ω]

/-- The weight of the outcomes in which plant `i` passes its panel and no other plant of the batch passes. -/
def aloneWeight (w : Ω → ℝ) {P : ℕ} (pass : Fin (P + 1) → Ω → Bool) (i : Fin (P + 1)) : ℝ :=
  ∑ o ∈ univ.filter (fun o => pass i o = true ∧ ∀ j, j ≠ i → pass j o = false), w o

/-- The weight of the outcomes in which exactly one of the batch's `P + 1` plants passes its panel. -/
def exactlyOneWeight (w : Ω → ℝ) {P : ℕ} (pass : Fin (P + 1) → Ω → Bool) : ℝ :=
  ∑ o ∈ univ.filter (fun o => (univ.filter (fun i => pass i o = true)).card = 1), w o

/-- (helper) Plant `i` passes alone exactly when the set of plants that pass is `{i}`. -/
theorem alone_iff {P : ℕ} (pass : Fin (P + 1) → Ω → Bool) (o : Ω) (i : Fin (P + 1)) :
    (pass i o = true ∧ ∀ j, j ≠ i → pass j o = false) ↔ univ.filter (fun j => pass j o = true) = {i} := by
  constructor
  · rintro ⟨hi, h⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hne
      rw [h j hne] at hj
      exact Bool.false_ne_true hj
    · rintro rfl
      exact hi
  · intro h
    have hm : ∀ j, pass j o = true ↔ j = i := fun j => by
      have := congrArg (j ∈ ·) h
      simpa using this
    refine ⟨(hm i).mpr rfl, fun j hj => ?_⟩
    cases hp : pass j o
    · rfl
    · exact absurd ((hm j).mp hp) hj

/-- (helper) "Exactly one plant passes" is the disjoint union over `i` of "plant `i` passes alone". -/
theorem exactly_eq_sum (w : Ω → ℝ) {P : ℕ} (pass : Fin (P + 1) → Ω → Bool) :
    exactlyOneWeight w pass = ∑ i, aloneWeight w pass i := by
  unfold exactlyOneWeight aloneWeight
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  simp only [alone_iff]
  by_cases h : (univ.filter fun i => pass i o = true).card = 1
  · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp h
    rw [if_pos h, hi0]
    simp [Finset.singleton_inj]
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun i _ => if_neg fun hi => h ?_).symm
    rw [hi]
    exact Finset.card_singleton i

/-- **Plants drawn alike have the same weight of passing alone (Proposition 7.10(c), "drawn alike").** Suppose the
batch's plants are exchangeable: for every plant `i` there is a relabeling `φ i` of the outcomes that keeps every
weight and swaps the roles of plant `0` and plant `i` (plant `j` passes in `φ i o` exactly when plant `swap 0 i j`
passes in `o`). Then "plant `i` passes and no other passes" has the same weight for every `i`: the premise `hsame` of
`Veil.Levers.hold_top_moment`. -/
theorem alone_same_of_exchangeable (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool)
    (φ : Fin (P + 1) → Ω ≃ Ω)
    (hw : ∀ i o, w (φ i o) = w o)
    (hswap : ∀ i j o, pass j (φ i o) = pass (Equiv.swap 0 i j) o) :
    ∀ i, aloneWeight w pass i = aloneWeight w pass 0 := by
  have key : ∀ i o, (pass i (φ i o) = true ∧ ∀ j, j ≠ i → pass j (φ i o) = false) ↔
      (pass 0 o = true ∧ ∀ j, j ≠ 0 → pass j o = false) := by
    intro i o
    simp only [hswap, Equiv.swap_apply_right]
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨h0, fun k hk => ?_⟩
      have := h (Equiv.swap 0 i k) (by
        intro e
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e
        exact hk e)
      rwa [Equiv.swap_apply_self] at this
    · rintro ⟨h0, h⟩
      refine ⟨h0, fun j hj => h _ ?_⟩
      intro e
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at e
      exact hj e
  intro i
  unfold aloneWeight
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (φ i)]
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases h : (pass 0 o = true ∧ ∀ j, j ≠ 0 → pass j o = false)
  · rw [if_pos ((key i o).mpr h), if_pos h, hw]
  · rw [if_neg (fun h' => h ((key i o).mp h')), if_neg h]

/-- **The top moment under a hold, from exchangeability (Proposition 7.10(c)).** With exchangeable plants, the weight
of "plant `0` passes its panel and none of the `P` others passes", which is `π^(P)_k` when `k_P = k` (a plant's panel
is then `k` seats drawn as a request's are), is the weight of "exactly one plant passes" divided by `P + 1`. -/
theorem hold_top_moment_exchangeable (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool)
    (φ : Fin (P + 1) → Ω ≃ Ω)
    (hw : ∀ i o, w (φ i o) = w o)
    (hswap : ∀ i j o, pass j (φ i o) = pass (Equiv.swap 0 i j) o) :
    aloneWeight w pass 0 = exactlyOneWeight w pass / (P + 1) := by
  have hs := alone_same_of_exchangeable w P pass φ hw hswap
  rw [exactly_eq_sum, Finset.sum_congr rfl fun i _ => hs i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  have hp : (P : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **A bound on "exactly one passes", divided by `P + 1`, bounds the top moment (Proposition 7.10(c), last
sentence).** Under the premise of `Veil.Levers.hold_top_moment`, if the chance that exactly one plant of a batch
passes is at most `U` (a bound from the draws of Proposition 8.3), the top moment is at most `U / (P + 1)`. -/
theorem hold_top_moment_bound (w : Ω → ℝ) (P : ℕ) (pass : Fin (P + 1) → Ω → Bool)
    (hsame : ∀ i, aloneWeight w pass i = aloneWeight w pass 0) (U : ℝ)
    (hU : exactlyOneWeight w pass ≤ U) :
    aloneWeight w pass 0 ≤ U / (P + 1) := by
  rw [exactly_eq_sum, Finset.sum_congr rfl fun i _ => hsame i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hU
  push_cast at hU
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Without plants drawn alike the division fails (control).** Two plants, one outcome of weight `1` in which only
the second passes: exactly one plant passes with weight `1`, and the first passes alone with weight `0`, not `1/2`. -/
theorem hold_top_moment_needs_alike :
    ∃ (w : Fin 1 → ℝ) (pass : Fin (1 + 1) → Fin 1 → Bool),
      exactlyOneWeight w pass = 1 ∧ aloneWeight w pass 0 = 0 ∧
      aloneWeight w pass 0 ≠ exactlyOneWeight w pass / 2 := by
  refine ⟨fun _ => 1, ![fun _ => false, fun _ => true], ?_, ?_, ?_⟩
  · rw [exactly_eq_sum, Fin.sum_univ_two]
    simp [aloneWeight, Fin.forall_fin_two]
  · simp [aloneWeight]
  · rw [exactly_eq_sum, Fin.sum_univ_two]
    simp [aloneWeight, Fin.forall_fin_two]

/-! ## C. Screening (Proposition 14.8): the pass chance is the one given compromise -/

/-- The weight of an event on a finite outcome space with weights `w`. -/
def prob (w : Ω → ℝ) (E : Ω → Prop) : ℝ := ∑ o ∈ univ.filter E, w o

/-- **Screening, on events (Proposition 14.8, the product step).** `C o` says the candidate is compromised and `A o`
that every assessor passes it. If the candidate is compromised with chance at most `ε`, and a compromised candidate
is passed by all assessors with chance at most `B` (the chance of `A` given `C`, written without a division), then
it is compromised and admitted with chance at most `ε * B`. -/
theorem screening_events (w : Ω → ℝ) (C A : Ω → Prop) (ε B : ℝ) (hB : 0 ≤ B)
    (hC : prob w C ≤ ε) (hpass : prob w (fun o => C o ∧ A o) ≤ B * prob w C) :
    prob w (fun o => C o ∧ A o) ≤ ε * B := by
  calc prob w (fun o => C o ∧ A o) ≤ B * prob w C := hpass
    _ ≤ B * ε := mul_le_mul_of_nonneg_left hC hB
    _ = ε * B := mul_comm B ε

/-- **The unconditional pass rate cannot stand in for it (control).** A law on two outcomes in which the candidate is
compromised with chance `1/10` and the assessors pass exactly the compromised candidate: they pass with chance `1/10`
overall, and the candidate is compromised and admitted with chance `1/10`, above `(1/10) * (1/10)`. -/
theorem screening_unconditional_fails :
    ∃ (w : Fin 2 → ℝ) (C A : Fin 2 → Prop),
      (∀ o, 0 ≤ w o) ∧ ∑ o, w o = 1 ∧ prob w C = 1 / 10 ∧ prob w A = 1 / 10 ∧
      (1 / 10 : ℝ) * (1 / 10) < prob w (fun o => C o ∧ A o) := by
  refine ⟨![1 / 10, 9 / 10], fun o => o = 0, fun o => o = 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro o; fin_cases o <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · simp [prob, Finset.sum_filter, Fin.sum_univ_two]
  · simp [prob, Finset.sum_filter, Fin.sum_univ_two]
  · simp [prob, Finset.sum_filter, Fin.sum_univ_two]; norm_num

/-! ## D. A record of no blind draw, when the draws share one cause (Proposition 8.3(a)) -/

/-- **Draws that share one cause count once (Proposition 8.3(a), the unit of a draw).** Let `0 < δ < 1` and `N > 0`.
A record of `N` draws says which were blind. Suppose the draws share one cause: with chance `x` all `N` are blind,
with chance `1 - x` none is, and no other record occurs. If a rule `U` is valid at level `δ` under every such law (at
every `x ∈ (0, 1)` the records on which `U r < x` have total chance at most `δ`), then its value on the record with no
blind draw is at least `1 - δ`, whatever `N` is. Under independent draws the same record certifies
`1 - δ ^ (1 / N)` (`Veil.Evidence.zero_record_bound_records`): a hundred plants of one round are one draw. -/
theorem zero_record_one_cause (δ : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (U : (Fin N → Bool) → ℝ)
    (hvalid : ∀ x : ℝ, 0 < x → x < 1 →
      ∑ r : Fin N → Bool,
        (if U r < x then (if (∀ i, r i = true) then x else if (∀ i, r i = false) then 1 - x else 0) else 0) ≤ δ) :
    1 - δ ≤ U (fun _ => false) := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hlt (by linarith : (0 : ℝ) < 1 - δ))
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_right _ _) hx1
  have hux : U (fun _ => false) < x := lt_of_le_of_lt (le_max_left _ _) hx1
  have hne : ¬ ∀ i : Fin N, (false : Bool) = true := fun h => Bool.false_ne_true (h ⟨0, hN⟩)
  have h := (Finset.single_le_sum (s := Finset.univ)
    (f := fun r : Fin N → Bool => if U r < x then
      (if (∀ i, r i = true) then x else if (∀ i, r i = false) then 1 - x else 0) else 0)
    (fun r _ => by split_ifs <;> linarith) (Finset.mem_univ (fun _ => false))).trans
    (hvalid x hx0 (by linarith))
  beta_reduce at h
  rw [if_pos hux, if_neg hne, if_pos (fun _ => rfl)] at h
  linarith

end

end Veil.LeversReferee
