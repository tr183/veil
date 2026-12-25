/-
veil: the guarantee composed end to end on one probability space, and the kernel that runs natively (Theorem 5.1,
Corollary 5.2, Section 10's guarantee, Section 11; Section 12; Appendix D; supplement Sections S8 and S10). PROOFS,
5 December 2026.
The definitions and statements are those of statements/Capstone_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Part 1. The kernel the program `veil-kernel` runs: `Veil.KernelExec.xstep`, written over Lean's core library, is
`Veil.KernelLimits.step` (`xstep_eq`), and its runs are the kernel's (`xrun_eq`); on Appendix D's log it reaches the
states of `Veil.BottleneckII.appB_replay` and refuses the seeded faults of `appB_faults` (`worked_xrun_appB`).
Part 2. The capstone. The world is a process on a finite alphabet of round outcomes and `μ` a law of its infinite paths
(`Veil.LedgerForever.IsPathLaw`), the probability space on which the coordinates generate the filtration; the bottleneck
sees `obs` of each outcome. A broker submits, in the round entered at each observed history, the opening of the round
(allotment, threshold, limits, demands) and then admissions, referrals, resolutions and exits, all functions of what the
bottleneck has observed, to the kernel `Veil.KernelLimits.step`. The certificate event is the conjunction of a
statistical certificate, the anytime-valid bound of Proposition 7.4(b) on the escape chance computed from planted
items (`Veil.Panels3.betU`), whose failure is the crossing of `1/δ_stat` by its betting process at the true escape
bound, and a structural certificate `Gstr`, whose failure has chance at most `δ_str`. From premise (H) as Proposition
S10.1 states it, given what the bottleneck observes; the seat cap `m` on the adversary's parties where the certificates
hold; plants missed at least as often as the adversary's attempts escape (the premise of Proposition 7.4(b)); the
acceptance by the kernel of the broker's trace along every reachable history; and the rule that a round is opened with
all limits zero while the certified bound exceeds the escape bound `ρ_k` the kernel's constant `c` was computed with,
the capstone concludes `Pr(severe harm through the bottleneck, ever) ≤ δ_stat + δ_str + L₀` on the space of paths,
with `L₀` the kernel's initial allowance. Each other premise of the modules it composes is discharged: spend by the
kernel's acceptance (`capstone_spend`), the round's certified hazard within its allotment by the kernel's certificate
(`capstone_cap`), the cover of Corollary 5.2's second form by `Veil.LedgerForever.foresight_chain`
(`capstone_cover`), `Pr(statistical certificate fails, ever) ≤ δ_stat` by Ville's inequality
(`Veil.Panels3.p719_bet_ville`, `capstone_ville`), and the passage from the tree to the paths by
`Veil.LedgerForever.measure_harmEver`. What stays a premise is listed in `capstone`'s docstring.
-/
import Veil.LedgerForever
import Veil.KernelLimits
import Veil.BottleneckII
import Veil.Panels3
import Veil.KernelExec
import Veil.Ancestry
import Veil.GuaranteeStopped

open scoped BigOperators ENNReal

open MeasureTheory

namespace Veil.Capstone

open Veil Veil.LedgerForever Veil.KernelExec

open Veil.Kernel (Params)

/-! ## Part 1. The kernel the program runs -/

section Exec

variable {n : ℕ}

/-- The kernel's parameters, read by the program. -/
def toXParams (P : Params n) : XParams n := ⟨P.m, P.c, P.u⟩

/-- The kernel's state, read by the program, field for field. -/
def toXState (s : KernelLimits.State n) : XState n :=
  ⟨s.remaining, s.spent, s.allot, s.thr, s.lim, s.dem, s.exp, s.held, s.gone⟩

/-- An event, read by the program. -/
def toXEvent : KernelLimits.Event n → XEvent n
  | .newRound a θ e D => .newRound a θ e D
  | .admit p x => .admit p x
  | .refer p => .refer p
  | .resolve p => .resolve p
  | .exit p => .exit p

/-- (helper) The program's sum over the parties is the sum over `Fin n`. -/
theorem fsum_eq (f : Fin n → ℕ) : fsum n f = ∑ p, f p := by
  rw [Fin.sum_univ_def]
  rfl

/-- (helper) The program's update is `Function.update`. -/
theorem upd_eq {γ : Type} (f : Fin n → γ) (p : Fin n) (v : γ) : upd f p v = Function.update f p v := by
  funext q
  simp [upd, Function.update_apply]

/-- (helper) The program's certificate is `Veil.KernelLimits.lpCost`. -/
theorem xlpCost_eq (P : Params n) (θ : ℕ) (e : Fin n → ℕ) :
    xlpCost (toXParams P) θ e = KernelLimits.lpCost P θ e := by
  simp only [xlpCost, KernelLimits.lpCost, fsum_eq, toXParams]

/-- **The program's step is the kernel's.** For every parameter, state and event, `xstep` returns the state
`Veil.KernelLimits.step` returns, read by the program, and refuses exactly what it refuses. -/
theorem xstep_eq (P : Params n) (s : KernelLimits.State n) (e : KernelLimits.Event n) :
    xstep (toXParams P) (toXState s) (toXEvent e) = (KernelLimits.step P s e).map toXState := by
  cases e with
  | newRound a θ e D =>
    simp only [toXEvent, xstep, KernelLimits.step, xlpCost_eq]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  | admit p x =>
    simp only [toXEvent, xstep, KernelLimits.step]
    split_ifs with h1 h2 h2
    · simp [toXState, upd_eq]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  | refer p => simp [toXEvent, xstep, KernelLimits.step, toXState, upd_eq]
  | resolve p => simp [toXEvent, xstep, KernelLimits.step, toXState, upd_eq]
  | exit p =>
    simp only [toXEvent, xstep, KernelLimits.step]
    split_ifs with h1 h2 h2
    · simp [toXState, upd_eq]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl

/-- **The program's runs are the kernel's.** A trace is accepted by `xrun` exactly when `Veil.KernelLimits.run` accepts
it, with the same final state. -/
theorem xrun_eq (P : Params n) : ∀ (es : List (KernelLimits.Event n)) (s : KernelLimits.State n),
    xrun (toXParams P) (toXState s) (es.map toXEvent) = (KernelLimits.run P s es).map toXState := by
  intro es
  induction es with
  | nil => intro s; rfl
  | cons e es ih =>
    intro s
    simp only [List.map_cons, xrun, KernelLimits.run, xstep_eq]
    cases KernelLimits.step P s e with
    | none => rfl
    | some s' => exact ih s'

/-- **The program's replay of an accepted trace.** If the kernel accepts a trace, the program's replay accepts every
event of it, and the state after its last event is the kernel's final state, read by the program. -/
theorem xreplay_accepted (P : Params n) : ∀ (es : List (KernelLimits.Event n)) (s s' : KernelLimits.State n),
    KernelLimits.run P s es = some s' →
      (∀ r ∈ xreplay (toXParams P) (toXState s) (es.map toXEvent), r.1 = true) ∧
      ∀ r ∈ (xreplay (toXParams P) (toXState s) (es.map toXEvent)).getLast?, r.2 = toXState s' := by
  intro es
  induction es with
  | nil => intro s s' _; simp [xreplay]
  | cons e es ih =>
    intro s s' h
    simp only [KernelLimits.run] at h
    cases hs : KernelLimits.step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      have hx : xstep (toXParams P) (toXState s) (toXEvent e) = some (toXState s1) := by
        rw [xstep_eq, hs]; rfl
      obtain ⟨h1, h2⟩ := ih s1 s' h
      simp only [List.map_cons, xreplay, hx]
      refine ⟨fun r hr => ?_, ?_⟩
      · rcases List.mem_cons.mp hr with hr | hr
        · rw [hr]
        · exact h1 r hr
      · cases es with
        | nil =>
          simp only [KernelLimits.run, Option.some.injEq] at h
          subst h
          simp [xreplay]
        | cons e2 es2 =>
          cases hl : xreplay (toXParams P) (toXState s1) ((e2 :: es2).map toXEvent) with
          | nil =>
            simp only [List.map_cons, xreplay] at hl
            split at hl <;> exact absurd hl (by simp)
          | cons r rs =>
            rw [hl] at h2
            rw [List.getLast?_cons_cons]
            exact h2

/-- **Appendix D's log, on the program's step.** On the kernel events of Appendix D's log, the program's run reaches,
after entries 27, 44, 59, 68 and 76 and at the end, the states of `Veil.BottleneckII.appB_replay` (read by the
program), and it refuses the seeded faults 2 and 3 of `Veil.BottleneckII.appB_faults`. -/
theorem worked_xrun_appB :
    (∀ k ∈ [28, 45, 60, 69, 77, 78],
      xrun (toXParams BottleneckII.PB) (toXState BottleneckII.sB)
        ((BottleneckII.kernelEvents (BottleneckII.appBLog.take k)).map toXEvent) =
      (BottleneckII.appBState k).map toXState) ∧
    xrun (toXParams BottleneckII.PB) (toXState BottleneckII.sB)
      ((BottleneckII.kernelEvents (BottleneckII.appBLog.take 38) ++ [KernelLimits.Event.admit 2 100]).map toXEvent) = none ∧
    (BottleneckII.appBState 60).map (fun s => xstep (toXParams BottleneckII.PB) (toXState s)
      (toXEvent (.newRound 90000000000 0 BottleneckII.limB1 BottleneckII.demB))) = some none := by
  refine ⟨fun k _ => xrun_eq _ _ _, ?_, ?_⟩
  · rw [xrun_eq, Option.isNone_iff_eq_none.mp BottleneckII.appB_faults.1]
    rfl
  · have h3 := BottleneckII.appB_faults.2.2.1
    cases h : BottleneckII.appBState 60 with
    | none => rw [h] at h3; exact absurd h3 (by simp)
    | some s =>
      rw [h] at h3
      simp only [Option.map_some, Option.some.injEq, Option.isNone_iff_eq_none] at h3
      simp only [Option.map_some, xstep_eq, h3, Option.map_none]

end Exec

/-! ## Part 2. The capstone -/

section Broker

variable {n : ℕ} {β : Type}

/-- Whether an event opens a round. -/
def isRound : KernelLimits.Event n → Bool
  | .newRound _ _ _ _ => true
  | _ => false

/-- A broker: in the round entered at the observed history `o` (round `|o|`), it opens the round with the allotment
`al o`, the threshold `th o`, the limits `lim o` and the demands `dem o`, and then submits the events `adm o`. Each is a
function of what the bottleneck has observed. -/
structure Broker (n : ℕ) (β : Type) where
  al : List β → ℕ
  th : List β → ℕ
  lim : List β → Fin n → ℕ
  dem : List β → Fin n → ℕ
  adm : List β → List (KernelLimits.Event n)

/-- The events of the round entered at `o`, in order. -/
def Broker.round (B : Broker n β) (o : List β) : List (KernelLimits.Event n) :=
  .newRound (B.al o) (B.th o) (B.lim o) (B.dem o) :: B.adm o

/-- The broker's trace before the round entered at `o`: the events of the earlier rounds, oldest first. -/
def Broker.before (B : Broker n β) : List β → List (KernelLimits.Event n)
  | [] => []
  | _ :: o => B.before o ++ B.round o

/-- The broker's trace through the round entered at `o`. -/
def Broker.through (B : Broker n β) (o : List β) : List (KernelLimits.Event n) :=
  B.before o ++ B.round o

/-- The exposure admitted to party `p` in the round entered at `o`: the kernel's `exp p` after the trace through that
round, in the kernel's unit; `0` if the kernel refuses the trace. -/
def Broker.exposure (P : Params n) (s₀ : KernelLimits.State n) (B : Broker n β) (o : List β) (p : Fin n) : ℝ :=
  match KernelLimits.run P s₀ (B.through o) with
  | some s => (s.exp p : ℝ)
  | none => 0

/-- (helper) A run of two traces is the run of the first followed by the run of the second. -/
theorem run_append (P : Params n) : ∀ (l₁ l₂ : List (KernelLimits.Event n)) (s : KernelLimits.State n),
    KernelLimits.run P s (l₁ ++ l₂) = (KernelLimits.run P s l₁).bind fun s' => KernelLimits.run P s' l₂ := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ s; rfl
  | cons e l ih =>
    intro l₂ s
    simp only [List.cons_append, KernelLimits.run]
    cases KernelLimits.step P s e with
    | none => rfl
    | some s' => exact ih l₂ s'

/-- (helper) An event that opens no round leaves the ledger, the allotment, the threshold, the limits and the demands
as they were. -/
theorem step_plain (P : Params n) (s s' : KernelLimits.State n) (e : KernelLimits.Event n) (he : isRound e = false)
    (h : KernelLimits.step P s e = some s') :
    s'.remaining = s.remaining ∧ s'.allot = s.allot ∧ s'.thr = s.thr ∧ s'.lim = s.lim ∧ s'.dem = s.dem := by
  cases e with
  | newRound a θ e D => simp [isRound] at he
  | admit p x =>
    simp only [KernelLimits.step] at h
    split_ifs at h
    cases h; simp
  | refer p => simp only [KernelLimits.step, Option.some.injEq] at h; cases h; simp
  | resolve p => simp only [KernelLimits.step, Option.some.injEq] at h; cases h; simp
  | exit p =>
    simp only [KernelLimits.step] at h
    split_ifs at h
    cases h; simp

/-- (helper) A trace of events that open no round leaves the ledger, the allotment, the threshold, the limits and
the demands as they were. -/
theorem run_plain (P : Params n) : ∀ (l : List (KernelLimits.Event n)) (s s' : KernelLimits.State n),
    (∀ e ∈ l, isRound e = false) → KernelLimits.run P s l = some s' →
    s'.remaining = s.remaining ∧ s'.allot = s.allot ∧ s'.thr = s.thr ∧ s'.lim = s.lim ∧ s'.dem = s.dem := by
  intro l
  induction l with
  | nil => intro s s' _ h; simp only [KernelLimits.run, Option.some.injEq] at h; subst h; simp
  | cons e l ih =>
    intro s s' hl h
    simp only [KernelLimits.run] at h
    cases hs : KernelLimits.step P s e with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some s1 =>
      rw [hs] at h
      obtain ⟨a1, a2, a3, a4, a5⟩ := step_plain P s s1 e (hl e (List.mem_cons_self ..)) hs
      obtain ⟨b1, b2, b3, b4, b5⟩ := ih s1 s' (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

/-- (helper) A round the kernel accepts: its allotment was within what remained, is debited from it, and after the
round the state keeps the kernel's invariant with the round's allotment, threshold and limits. -/
theorem round_accepted (P : Params n) (B : Broker n β) (o : List β)
    (hadm : ∀ e ∈ B.adm o, isRound e = false) (s s' : KernelLimits.State n)
    (h : KernelLimits.run P s (B.round o) = some s') :
    B.al o ≤ s.remaining ∧ s'.remaining = s.remaining - B.al o ∧ s'.allot = B.al o ∧ s'.thr = B.th o ∧
      s'.lim = B.lim o ∧ KernelLimits.Inv P s' := by
  simp only [Broker.round, KernelLimits.run] at h
  cases hs : KernelLimits.step P s (.newRound (B.al o) (B.th o) (B.lim o) (B.dem o)) with
  | none => rw [hs] at h; exact absurd h (by simp)
  | some s1 =>
    rw [hs] at h
    simp only [KernelLimits.step] at hs
    split_ifs at hs with hg
    cases hs
    simp only at h
    obtain ⟨b1, b2, b3, b4, -⟩ := run_plain P (B.adm o) _ s' hadm h
    exact ⟨hg.1, b1, b2, b3, b4, KernelLimits.run_inv P (B.adm o) _ s' ⟨fun p => Nat.zero_le _, hg.2⟩ h⟩

/-- (helper) A trace accepted through a round is accepted before it, and the round is accepted from there. -/
theorem through_split (P : Params n) (B : Broker n β) (o : List β) (s₀ s : KernelLimits.State n)
    (h : KernelLimits.run P s₀ (B.through o) = some s) :
    ∃ s₁, KernelLimits.run P s₀ (B.before o) = some s₁ ∧ KernelLimits.run P s₁ (B.round o) = some s := by
  simp only [Broker.through, run_append] at h
  cases h1 : KernelLimits.run P s₀ (B.before o) with
  | none => rw [h1] at h; exact absurd h (by simp)
  | some s₁ => rw [h1] at h; exact ⟨s₁, rfl, h⟩

/-- (helper) What remains of the kernel's allowance before the round entered at `h`'s observed history is, in the unit
`scale`, what remains of the ledger `remaining` of `Veil.Ledger` with the broker's allotments. -/
theorem before_remaining {α : Type} (P : Params n) (B : Broker n β) (obs : α → β) (s₀ : KernelLimits.State n)
    (scale : ℝ) (hadm : ∀ o, ∀ e ∈ B.adm o, isRound e = false) :
    ∀ (h : List α) (s : KernelLimits.State n), KernelLimits.run P s₀ (B.before (h.map obs)) = some s →
      (s.remaining : ℝ) / scale =
        remaining ((s₀.remaining : ℝ) / scale) (fun h' => (B.al (h'.map obs) : ℝ) / scale) h := by
  intro h
  induction h with
  | nil =>
    intro s hs
    simp only [List.map_nil, Broker.before, KernelLimits.run, Option.some.injEq] at hs
    subst hs
    rfl
  | cons x h ih =>
    intro s hs
    simp only [List.map_cons, Broker.before, run_append] at hs
    cases h1 : KernelLimits.run P s₀ (B.before (h.map obs)) with
    | none => rw [h1] at hs; exact absurd hs (by simp)
    | some s₁ =>
      rw [h1] at hs
      obtain ⟨hle, hrem, -⟩ := round_accepted P B (h.map obs) (hadm _) s₁ s hs
      simp only [remaining]
      rw [← ih s₁ h1, hrem, Nat.cast_sub hle, sub_div]

/-- **Spend, from the kernel.** If the kernel accepts the broker's trace through the round entered at every reachable
history, the allotments, in the unit `scale > 0`, meet the spend premise of Corollary 5.2's second form, from the
allowance `L₀ = remaining₀/scale`. -/
theorem capstone_spend {α : Type} [Fintype α] (Q : Process α) (obs : α → β) (P : Params n)
    (s₀ : KernelLimits.State n) (B : Broker n β) (scale : ℝ) (hscale : 0 < scale)
    (hadm : ∀ o, ∀ e ∈ B.adm o, isRound e = false)
    (hacc : ∀ h, Reach Q h → (KernelLimits.run P s₀ (B.through (h.map obs))).isSome = true) :
    ∀ h, Reach Q h → (B.al (h.map obs) : ℝ) / scale ≤
      remaining ((s₀.remaining : ℝ) / scale) (fun h' => (B.al (h'.map obs) : ℝ) / scale) h := by
  intro h hr
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hacc h hr)
  obtain ⟨s₁, h1, h2⟩ := through_split P B _ s₀ s hs
  obtain ⟨hle, -⟩ := round_accepted P B _ (hadm _) s₁ s h2
  rw [← before_remaining P B obs s₀ scale hadm h s₁ h1]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hscale.le

/-- (helper) The sum of the `m` largest entries of the zero vector is zero. -/
theorem topSum_zero (m : ℕ) : topSum m (fun _ : Fin n => (0 : ℝ)) = 0 := by
  unfold topSum
  split_ifs with h
  · simp
  · rfl

/-- (helper) The certificate rises with the limits. -/
theorem lpCost_mono (P : Params n) (θ : ℕ) (e e' : Fin n → ℕ) (h : ∀ p, e p ≤ e' p) :
    KernelLimits.lpCost P θ e ≤ KernelLimits.lpCost P θ e' := by
  unfold KernelLimits.lpCost
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Finset.sum_le_sum fun p _ => Nat.sub_le_sub_right (h p) θ) _))
    (Finset.sum_le_sum fun p _ => Nat.mul_le_mul_left _ (h p))

/-- **The round's certified hazard within its allotment, from the kernel.** Let the certified deliberate hazard per unit
of exposure, `γ·(s̄ + (1 − s̄)·ρ_k)`, be at most the kernel's `c` in the unit `scale`, and the parties' own hazards be
the kernel's `u p` in that unit. Then at every observed history the hazard of Proposition S10.1 at the exposures the
kernel admitted, `γ·ῑ·Top_m(e) + Σ_p u_p e_p`, is within the round's allotment `al o / scale`. -/
theorem capstone_cap (P : Params n) (s₀ : KernelLimits.State n) (B : Broker n β) (scale γ ρk sbar : ℝ)
    (hscale : 0 < scale) (hadm : ∀ o, ∀ e ∈ B.adm o, isRound e = false)
    (hc : γ * (sbar + (1 - sbar) * ρk) ≤ (P.c : ℝ) / scale) (o : List β) :
    hazard P.m (γ * (sbar + (1 - sbar) * ρk)) (fun p => (P.u p : ℝ) / scale) (B.exposure P s₀ o) ≤
      (B.al o : ℝ) / scale := by
  have hal : (0 : ℝ) ≤ (B.al o : ℝ) / scale := div_nonneg (Nat.cast_nonneg _) hscale.le
  unfold Broker.exposure
  cases hrun : KernelLimits.run P s₀ (B.through o) with
  | none =>
    simp only [hazard, topSum_zero, mul_zero, Finset.sum_const_zero, add_zero]
    exact hal
  | some s =>
    simp only
    obtain ⟨s₁, -, h2⟩ := through_split P B o s₀ s hrun
    obtain ⟨-, -, hallot, -, -, hI⟩ := round_accepted P B o (hadm o) s₁ s h2
    have hsound := KernelLimits.lpCost_sound P s.thr s.exp
    have hmono := lpCost_mono P s.thr s.exp s.lim fun p => le_trans (hI.1 p) (min_le_right _ _)
    have hle : KernelLimits.lpCost P s.thr s.exp ≤ B.al o := hallot ▸ le_trans hmono hI.2
    have hT : 0 ≤ topSum P.m (fun p => (s.exp p : ℝ)) := by
      rw [← topSum_zero (n := n) P.m]
      exact topSum_mono P.m _ _ fun p => Nat.cast_nonneg _
    unfold hazard
    calc γ * (sbar + (1 - sbar) * ρk) * topSum P.m (fun p => (s.exp p : ℝ)) +
          ∑ p, (P.u p : ℝ) / scale * (s.exp p : ℝ)
        ≤ (P.c : ℝ) / scale * topSum P.m (fun p => (s.exp p : ℝ)) +
          ∑ p, (P.u p : ℝ) / scale * (s.exp p : ℝ) := by gcongr
      _ = ((P.c : ℝ) * topSum P.m (fun p => (s.exp p : ℝ)) + ∑ p, (P.u p : ℝ) * (s.exp p : ℝ)) / scale := by
          rw [add_div, Finset.sum_div]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ((KernelLimits.lpCost P s.thr s.exp : ℕ) : ℝ) / scale := div_le_div_of_nonneg_right hsound hscale.le
      _ ≤ (B.al o : ℝ) / scale := div_le_div_of_nonneg_right (by exact_mod_cast hle) hscale.le

/-- (helper) A round opened with every limit zero admits no exposure. -/
theorem exposure_zero (P : Params n) (s₀ : KernelLimits.State n) (B : Broker n β)
    (hadm : ∀ o, ∀ e ∈ B.adm o, isRound e = false) (o : List β) (hz : ∀ p, B.lim o p = 0) (p : Fin n) :
    B.exposure P s₀ o p = 0 := by
  unfold Broker.exposure
  cases hrun : KernelLimits.run P s₀ (B.through o) with
  | none => rfl
  | some s =>
    simp only
    obtain ⟨s₁, -, h2⟩ := through_split P B o s₀ s hrun
    obtain ⟨-, -, -, -, hlim, hI⟩ := round_accepted P B o (hadm o) s₁ s h2
    have := le_trans (hI.1 p) (min_le_right _ _)
    rw [hlim, hz p] at this
    simp [Nat.le_zero.mp this]

end Broker

section Certificates

variable {α β : Type}

/-- The statistical certificate after the world history `h`: at every prefix of what the bottleneck has observed, the
betting process of Proposition 7.4(b) (`Veil.Panels3.betM`) on the planted items' scores `Yo`, with bets `lamo`, at
the true escape bound `ρ`, is below `1/δ`. -/
noncomputable def certStat (obs : α → β) (Yo : List β → β → ℝ) (lamo : List β → ℝ) (ρ δ : ℝ) (h : List α) : Bool :=
  (h.map obs).tails.all fun o => decide (Panels3.betM Yo lamo ρ o < 1 / δ)

/-- The certificate event: the statistical certificate and the structural one, `Gstr`, both hold. -/
noncomputable def capG (obs : α → β) (Yo : List β → β → ℝ) (lamo : List β → ℝ) (ρ δ : ℝ) (Gstr : List α → Bool)
    (h : List α) : Bool :=
  certStat obs Yo lamo ρ δ h && Gstr h

/-- (helper) The betting process on the world's histories is the one on what the bottleneck observes. -/
theorem betM_map (obs : α → β) (Yo : List β → β → ℝ) (lamo : List β → ℝ) (x : ℝ) : ∀ h : List α,
    Panels3.betM (fun h y => Yo (h.map obs) (obs y)) (fun h => lamo (h.map obs)) x h =
      Panels3.betM Yo lamo x (h.map obs) := by
  intro h
  induction h with
  | nil => rfl
  | cons y h ih => simp only [Panels3.betM, List.map_cons, ih]

/-- (helper) The statistical certificate after one more round. -/
theorem certStat_cons (obs : α → β) (Yo : List β → β → ℝ) (lamo : List β → ℝ) (ρ δ : ℝ) (x : α) (h : List α) :
    certStat obs Yo lamo ρ δ (x :: h) =
      (decide (Panels3.betM Yo lamo ρ (obs x :: h.map obs) < 1 / δ) && certStat obs Yo lamo ρ δ h) := by
  simp [certStat, List.tails]

/-- (helper) Where the statistical certificate holds, the betting process is below `1/δ` at every prefix of what has
been observed. -/
theorem certStat_clean (obs : α → β) (Yo : List β → β → ℝ) (lamo : List β → ℝ) (ρ δ : ℝ) (h : List α)
    (hG : certStat obs Yo lamo ρ δ h = true) :
    ∀ o', o' <:+ h.map obs → Panels3.betM Yo lamo ρ o' < 1 / δ := by
  intro o' ho'
  have := List.all_eq_true.mp hG o' ((List.mem_tails _ _).mpr ho')
  exact of_decide_eq_true this

/-- (helper) From a history at which the statistical certificate holds, its failure within `n` rounds has at most the
chance that the betting process crosses `1/δ` within them. -/
theorem certStat_fail_le [Fintype α] (Q : Process α) (obs : α → β) (Yo : List β → β → ℝ) (lamo : List β → ℝ)
    (ρ δ : ℝ) : ∀ (k : ℕ) (h : List α), certStat obs Yo lamo ρ δ h = true →
      failWithin Q (certStat obs Yo lamo ρ δ) k h ≤
        harmWithin Q (fun h y => decide (1 / δ ≤ Panels3.betM Yo lamo ρ ((y :: h).map obs))) k h := by
  intro k
  induction k with
  | zero => intro h _; simp [failWithin, harmWithin]
  | succ k ih =>
    intro h hG
    simp only [failWithin, harmWithin]
    refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (Q.nonneg h x)
    rw [certStat_cons, hG, Bool.and_true]
    simp only [List.map_cons]
    by_cases hb : Panels3.betM Yo lamo ρ (obs x :: h.map obs) < 1 / δ
    · have e1 : decide (Panels3.betM Yo lamo ρ (obs x :: h.map obs) < 1 / δ) = true := decide_eq_true hb
      have e2 : decide (1 / δ ≤ Panels3.betM Yo lamo ρ (obs x :: h.map obs)) = false :=
        decide_eq_false (not_le.mpr hb)
      have hG' : certStat obs Yo lamo ρ δ (x :: h) = true := by rw [certStat_cons, hG, e1]; rfl
      simp only [e1, e2, ↓reduceIte, Bool.false_eq_true]
      have := ih (x :: h) hG'
      simpa only [List.map_cons] using this
    · have e1 : decide (Panels3.betM Yo lamo ρ (obs x :: h.map obs) < 1 / δ) = false := decide_eq_false hb
      have e2 : decide (1 / δ ≤ Panels3.betM Yo lamo ρ (obs x :: h.map obs)) = true :=
        decide_eq_true (not_lt.mp hb)
      simp only [e1, e2, ↓reduceIte, Bool.false_eq_true, le_refl]

/-- **Coverage of the statistical certificate (Ville's inequality).** Let the planted items' scores `Yo ∈ [0, 1]` and
the bets `lamo ∈ [0, 1]` be functions of what the bottleneck observes, and let a plant be missed, given the world's
history, with chance at least `ρ ∈ [0, 1]` (`hmean`: plants are as hard to catch as the adversary's attempts, which
escape with chance at most `ρ`). Then, with `0 < δ < 1`, the statistical certificate holds at the start and fails,
ever, with chance at most `δ`: `Veil.Panels3.p719_bet_ville` read on the world's process. -/
theorem capstone_ville [Fintype α] (Q : Process α) (obs : α → β) (Yo : List β → β → ℝ) (lamo : List β → ℝ)
    (ρ δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hY : ∀ o y, 0 ≤ Yo o y ∧ Yo o y ≤ 1)
    (hlam : ∀ o, 0 ≤ lamo o ∧ lamo o ≤ 1) (hρ0 : 0 ≤ ρ)
    (hmean : ∀ h, Reach Q h → ρ ≤ ∑ x, Q.law h x * Yo (h.map obs) (obs x)) :
    certStat obs Yo lamo ρ δ [] = true ∧ failEver Q (certStat obs Yo lamo ρ δ) [] ≤ δ := by
  have hb : Panels3.betM Yo lamo ρ [] < 1 / δ := by
    simp only [Panels3.betM]
    rw [lt_div_iff₀ hδ0]
    linarith
  have h0 : certStat obs Yo lamo ρ δ [] = true := by
    simp only [certStat, List.map_nil, List.tails, List.all_cons, List.all_nil, Bool.and_true]
    exact decide_eq_true hb
  refine ⟨h0, ciSup_le fun k => ?_⟩
  refine le_trans (certStat_fail_le Q obs Yo lamo ρ δ k [] h0) ?_
  have hv := Panels3.p719_bet_ville Q (fun h y => Yo (h.map obs) (obs y)) (fun h => lamo (h.map obs)) ρ δ hδ0
    (fun h y => hY _ _) (fun h => hlam _) hρ0 hmean k
  simpa only [betM_map] using hv

end Certificates

section Capstone

variable {α β : Type} {n : ℕ}

/-- **The cover of Corollary 5.2's second form, derived.** Under the premises of `capstone`, given each observed
history the chance that the certificates hold and the next round brings a severe harm through the bottleneck is at
most the round's allotment `al o / scale`; and the chances within every `T` rounds and ever are bounded as in
Theorem 5.1. -/
theorem capstone_cover [Fintype α] [DecidableEq β] (Q : Process α) (obs : α → β) (harm : List α → α → Bool)
    (P : Params n) (s₀ : KernelLimits.State n) (B : Broker n β) (scale : ℝ)
    (Yo : List β → β → ℝ) (lamo : List β → ℝ) (ρ δstat : ℝ) (Gstr : List α → Bool)
    (γ ρk sbar : ℝ) (blind : List α → Bool) (A : List α → Finset (Fin n)) (att esc hm : List α → Fin n → ℝ)
    (own : List α → ℝ)
    (hmn : P.m ≤ n) (hscale : 0 < scale) (hadm : ∀ o, ∀ e ∈ B.adm o, isRound e = false)
    (hacc : ∀ h, Reach Q h → (KernelLimits.run P s₀ (B.through (h.map obs))).isSome = true)
    (hpause : ∀ o, ρk < Panels3.betU Yo lamo δstat o → ∀ p, B.lim o p = 0)
    (hc : γ * (sbar + (1 - sbar) * ρk) ≤ (P.c : ℝ) / scale) (hγ : 0 ≤ γ) (hρk0 : 0 ≤ ρk) (hρk1 : ρk ≤ 1)
    (hY : ∀ o y, 0 ≤ Yo o y ∧ Yo o y ≤ 1) (hlam : ∀ o, 0 ≤ lamo o ∧ lamo o ≤ 1) (hρ1 : ρ ≤ 1)
    (hesc : ∀ h p, capG obs Yo lamo ρ δstat Gstr h = true → blind h = false → esc h p ≤ ρ)
    (hs : ∀ (t : ℕ) (o : List β), ∑ f : Fin t → α, (if (List.ofFn f).map obs = o then
        Measured.mass Q (List.ofFn f) * (if blind (List.ofFn f) && capG obs Yo lamo ρ δstat Gstr (List.ofFn f)
          then 1 else 0) else 0) ≤ sbar * Measured.obsMass Q obs t o)
    (hA : ∀ h, capG obs Yo lamo ρ δstat Gstr h = true → (A h).card ≤ P.m)
    (hatt0 : ∀ h p, 0 ≤ att h p) (hatt1 : ∀ h p, att h p ≤ 1)
    (hesc0 : ∀ h p, 0 ≤ esc h p) (hesc1 : ∀ h p, esc h p ≤ 1)
    (hhm0 : ∀ h p, 0 ≤ hm h p)
    (hhm : ∀ h p, capG obs Yo lamo ρ δstat Gstr h = true → hm h p ≤ γ * B.exposure P s₀ (h.map obs) p)
    (hharm : ∀ h, Reach Q h → capG obs Yo lamo ρ δstat Gstr h = true →
      harmNext Q harm h ≤ ∑ p ∈ A h, att h p * esc h p * hm h p + own h)
    (hown : ∀ (t : ℕ) (o : List β), ∑ f : Fin t → α, (if (List.ofFn f).map obs = o then
        Measured.mass Q (List.ofFn f) * (if capG obs Yo lamo ρ δstat Gstr (List.ofFn f) then own (List.ofFn f)
          else 0) else 0) ≤ (∑ p, (P.u p : ℝ) / scale * B.exposure P s₀ o p) * Measured.obsMass Q obs t o)
    (hG : capG obs Yo lamo ρ δstat Gstr [] = true) :
    (∀ (t : ℕ) (o : List β), Measured.jointHarm Q obs harm (capG obs Yo lamo ρ δstat Gstr) t o ≤
      (B.al o : ℝ) / scale * Measured.obsMass Q obs t o) ∧
    (∀ T, harmWithin Q harm T [] ≤ failWithin Q (capG obs Yo lamo ρ δstat Gstr) T [] +
      (s₀.remaining : ℝ) / scale) ∧
    harmEver Q harm [] ≤ failEver Q (capG obs Yo lamo ρ δstat Gstr) [] + (s₀.remaining : ℝ) / scale := by
  set G := capG obs Yo lamo ρ δstat Gstr with hGdef
  set U : List β → ℝ := fun o => Panels3.betU Yo lamo δstat o with hU
  set esc' : List α → Fin n → ℝ := fun h p => if U (h.map obs) ≤ ρk then esc h p else 0 with hesc'
  have hcard : P.m ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hmn
  have hdraw : ∀ h p, G h = true → blind h = false → esc' h p ≤ ρk := by
    intro h p hGh hb
    simp only [hesc']
    split_ifs with hUk
    · have hst : certStat obs Yo lamo ρ δstat h = true := by
        simp only [hGdef, capG, Bool.and_eq_true] at hGh; exact hGh.1
      have hge := Panels3.p719_betU_ge Yo lamo hY hlam δstat ρ hρ1 (h.map obs)
        (certStat_clean obs Yo lamo ρ δstat h hst)
      linarith [hesc h p hGh hb]
    · exact hρk0
  have hharm' : ∀ h, Reach Q h → G h = true →
      harmNext Q harm h ≤ ∑ p ∈ A h, att h p * esc' h p * hm h p + own h := by
    intro h hr hGh
    have e : ∑ p ∈ A h, att h p * esc h p * hm h p = ∑ p ∈ A h, att h p * esc' h p * hm h p := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [hesc']
      split_ifs with hUk
      · rfl
      · have hz := exposure_zero P s₀ B hadm (h.map obs) (hpause _ (lt_of_not_ge hUk)) p
        have h1 := hhm h p hGh
        rw [hz, mul_zero] at h1
        have h0 : hm h p = 0 := le_antisymm h1 (hhm0 h p)
        rw [h0]; ring
    rw [← e]
    exact hharm h hr hGh
  have hspend := capstone_spend Q obs P s₀ B scale hscale hadm hacc
  have hcap : ∀ o, hazard P.m (γ * (sbar + (1 - sbar) * ρk)) (fun p => (P.u p : ℝ) / scale)
      (B.exposure P s₀ o) ≤ (B.al o : ℝ) / scale :=
    capstone_cap P s₀ B scale γ ρk sbar hscale hadm hc
  have hfc := foresight_chain Q obs harm G ((s₀.remaining : ℝ) / scale) (fun o => (B.al o : ℝ) / scale) P.m γ ρk
    sbar (fun _ p => (P.u p : ℝ) / scale) (B.exposure P s₀) blind A att esc' hm own hcard hγ hρk0 hρk1
    (fun o p => by
      unfold Broker.exposure
      cases KernelLimits.run P s₀ (B.through o) with
      | none => exact le_rfl
      | some s => exact Nat.cast_nonneg _)
    hs hA hatt0 hatt1
    (fun h p => by simp only [hesc']; split_ifs; exacts [hesc0 h p, le_rfl])
    (fun h p => by simp only [hesc']; split_ifs; exacts [hesc1 h p, zero_le_one])
    hdraw hhm0 hhm hharm' hown hcap hspend hG
  obtain ⟨hj, hT, hE⟩ := hfc
  refine ⟨fun t o => (hj t o).trans
    (mul_le_mul_of_nonneg_right (hcap o) (Measured.obsMass_nonneg Q obs t o)), hT, hE⟩

/-- **The capstone: severe harm through the bottleneck, ever, on one probability space.** Let `μ` be a law of the
infinite paths of the world's process `Q` (`IsPathLaw`); the bottleneck observes `obs` of each round's outcome; a
broker `B` submits each round's events, functions of what the bottleneck has observed, to the kernel
`Veil.KernelLimits.step` with parameters `P` (the adversary's size `m ≤ n`, the certified `c` and `u p` in the unit
`scale`) from the state `s₀`. The certificate event is `capG`: the statistical certificate `certStat` on the planted
items, and a structural certificate `Gstr`. The premises are of five kinds.
(1) The hazard premise (H) on the world's histories where the certificates hold, as Proposition S10.1 states it: the
chance of a severe harm through the bottleneck in the next round is at most `Σ_{p ∈ A h} att·esc·hm + own` over the
adversary's parties `A h` (`hharm`); an escaped attempt through party `p` harms with chance at most `γ` times the
exposure the kernel admitted to `p` (`hhm`); given each observed history, the round is blind while the certificates
hold with chance at most `s̄` (`hs`), and the parties' own hazard averages to at most `Σ_p (u p/scale)·e p` (`hown`).
(2) The seat cap: where the certificates hold the adversary holds at most `m` parties (`hA`). (3) Plant
exchangeability: outside blind rounds an attempt escapes with chance at most `ρ` (`hesc`), and a plant is missed, given
the world's history, with chance at least `ρ` (`hmean`); scores and bets lie in `[0, 1]`. (4) The structural failure
term: `Gstr` holds at the start and fails, ever, with chance at most `δ_str` on the paths (`hstr`). (5) The kernel:
it accepts the broker's trace through the round entered at every reachable history (`hacc`); each round's events after
its opening open no round (`hadm`); a round is opened with every limit zero while the certified bound
`Veil.Panels3.betU` exceeds `ρ_k` (`hpause`); and `γ·(s̄ + (1 − s̄)ρ_k) ≤ c/scale` (`hc`). Then the chance on the paths
of a severe harm through the bottleneck in some round is at most `δ_stat + δ_str + L₀`, with `L₀ = remaining₀/scale`,
and so is the chance of one within every `T` rounds. Spend, the cover of the joint event, the certified hazard within
each allotment, the coverage `Pr(certStat fails ever) ≤ δ_stat` and the passage to the paths are derived. -/
theorem capstone [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq β] (Q : Process α)
    (μ : Measure (ℕ → α)) (hμ : IsPathLaw Q μ) (obs : α → β) (harm : List α → α → Bool)
    (P : Params n) (s₀ : KernelLimits.State n) (B : Broker n β) (scale : ℝ)
    (Yo : List β → β → ℝ) (lamo : List β → ℝ) (ρ δstat δstr : ℝ) (Gstr : List α → Bool)
    (γ ρk sbar : ℝ) (blind : List α → Bool) (A : List α → Finset (Fin n)) (att esc hm : List α → Fin n → ℝ)
    (own : List α → ℝ)
    (hmn : P.m ≤ n) (hscale : 0 < scale) (hadm : ∀ o, ∀ e ∈ B.adm o, isRound e = false)
    (hacc : ∀ h, Reach Q h → (KernelLimits.run P s₀ (B.through (h.map obs))).isSome = true)
    (hpause : ∀ o, ρk < Panels3.betU Yo lamo δstat o → ∀ p, B.lim o p = 0)
    (hc : γ * (sbar + (1 - sbar) * ρk) ≤ (P.c : ℝ) / scale) (hγ : 0 ≤ γ) (hρk0 : 0 ≤ ρk) (hρk1 : ρk ≤ 1)
    (hδ0 : 0 < δstat) (hδ1 : δstat < 1)
    (hY : ∀ o y, 0 ≤ Yo o y ∧ Yo o y ≤ 1) (hlam : ∀ o, 0 ≤ lamo o ∧ lamo o ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hmean : ∀ h, Reach Q h → ρ ≤ ∑ x, Q.law h x * Yo (h.map obs) (obs x))
    (hesc : ∀ h p, capG obs Yo lamo ρ δstat Gstr h = true → blind h = false → esc h p ≤ ρ)
    (hGstr : Gstr [] = true) (hstr : μ.real {ω | ∃ t, Gstr (pathHist ω (t + 1)) = false} ≤ δstr)
    (hs : ∀ (t : ℕ) (o : List β), ∑ f : Fin t → α, (if (List.ofFn f).map obs = o then
        Measured.mass Q (List.ofFn f) * (if blind (List.ofFn f) && capG obs Yo lamo ρ δstat Gstr (List.ofFn f)
          then 1 else 0) else 0) ≤ sbar * Measured.obsMass Q obs t o)
    (hA : ∀ h, capG obs Yo lamo ρ δstat Gstr h = true → (A h).card ≤ P.m)
    (hatt0 : ∀ h p, 0 ≤ att h p) (hatt1 : ∀ h p, att h p ≤ 1)
    (hesc0 : ∀ h p, 0 ≤ esc h p) (hesc1 : ∀ h p, esc h p ≤ 1)
    (hhm0 : ∀ h p, 0 ≤ hm h p)
    (hhm : ∀ h p, capG obs Yo lamo ρ δstat Gstr h = true → hm h p ≤ γ * B.exposure P s₀ (h.map obs) p)
    (hharm : ∀ h, Reach Q h → capG obs Yo lamo ρ δstat Gstr h = true →
      harmNext Q harm h ≤ ∑ p ∈ A h, att h p * esc h p * hm h p + own h)
    (hown : ∀ (t : ℕ) (o : List β), ∑ f : Fin t → α, (if (List.ofFn f).map obs = o then
        Measured.mass Q (List.ofFn f) * (if capG obs Yo lamo ρ δstat Gstr (List.ofFn f) then own (List.ofFn f)
          else 0) else 0) ≤ (∑ p, (P.u p : ℝ) / scale * B.exposure P s₀ o p) * Measured.obsMass Q obs t o) :
    μ.real {ω | ∃ t, harm (pathHist ω t) (ω t) = true} ≤ δstat + δstr + (s₀.remaining : ℝ) / scale ∧
    ∀ T, μ.real {ω | ∃ t < T, harm (pathHist ω t) (ω t) = true} ≤ δstat + δstr + (s₀.remaining : ℝ) / scale := by
  have := isProbabilityMeasure_of_isPathLaw Q μ hμ
  set G := capG obs Yo lamo ρ δstat Gstr with hGdef
  obtain ⟨hst0, hville⟩ := capstone_ville Q obs Yo lamo ρ δstat hδ0 hδ1 hY hlam hρ0 hmean
  have hG : G [] = true := by simp only [hGdef, capG, hst0, hGstr, Bool.and_self]
  obtain ⟨-, -, hE⟩ := capstone_cover Q obs harm P s₀ B scale Yo lamo ρ δstat Gstr γ ρk sbar blind A att esc hm own
    hmn hscale hadm hacc hpause hc hγ hρk0 hρk1 hY hlam hρ1 hesc hs hA hatt0 hatt1 hesc0 hesc1 hhm0 hhm hharm
    hown hG
  obtain ⟨m1, m2⟩ := measure_harmEver Q μ hμ harm G
  obtain ⟨-, m3⟩ := measure_harmEver Q μ hμ harm (certStat obs Yo lamo ρ δstat)
  have hsub : {ω : ℕ → α | ∃ t, G (pathHist ω (t + 1)) = false} ⊆
      {ω | ∃ t, certStat obs Yo lamo ρ δstat (pathHist ω (t + 1)) = false} ∪
        {ω | ∃ t, Gstr (pathHist ω (t + 1)) = false} := by
    rintro ω ⟨t, ht⟩
    simp only [hGdef, capG, Bool.and_eq_false_iff] at ht
    rcases ht with ht | ht
    · exact Or.inl ⟨t, ht⟩
    · exact Or.inr ⟨t, ht⟩
  have hfail : failEver Q G [] ≤ δstat + δstr := by
    rw [← m2]
    refine le_trans (measureReal_mono hsub) (le_trans (measureReal_union_le _ _) ?_)
    rw [m3]
    linarith
  have hever : μ.real {ω | ∃ t, harm (pathHist ω t) (ω t) = true} ≤ δstat + δstr + (s₀.remaining : ℝ) / scale := by
    rw [m1]; linarith
  refine ⟨hever, fun T => le_trans (measureReal_mono ?_) hever⟩
  rintro ω ⟨t, -, ht⟩
  exact ⟨t, ht⟩

/-- (helper) Where the certificate has held throughout, it holds. -/
theorem certHeld_last (G : List α → Bool) : ∀ h, GuaranteeStopped.certHeld G h → G h = true
  | [], hh => hh
  | _ :: _, hh => hh.2

/-- **The capstone with removal (Section 10's guarantee with removal, stopped form), within `T` rounds.** The setting
and the kernel's premises are those of `capstone`, with the harms split into deliberate attempts in the
removal-backed class (`harm₁`) and all others (`harm₂`). Removal's race is asked given what the adversary knows, so the
hazard premise for `harm₂` is asked on the world's histories, wherever the certificates have held so far: the chance of
a harm of the second kind in the next round is at most `Σ_{p ∈ A h} att·esc·hm + own` (`hharm`), with the adversary's
parties at most `m` (`hA`), an escaped attempt harming with chance at most `γ` times the kernel's exposure (`hhm`), the
parties' own hazard at most `Σ_p (u p/scale)·e p` (`hown`), and, as plant exchangeability, every attempt escaping with
chance at most `ρ` (`hesc`, blind rounds included) while plants are missed with chance at least `ρ` (`hmean`). A round
is opened with every limit zero while the certified bound exceeds `ρ_k` (`hpause`), and `γ·ρ_k ≤ c/scale` (`hc`). The
race's premises are those of `Veil.GuaranteeStopped.guarantee_with_removal_stopped` (the ratio `η_t/κ_t ≤ ρ̄` asked
while the certificates have held, the lives `M₀ + Σ_{t<T} λ_t` counted by the registry). Then on the paths
`Pr(a harm of either kind within T rounds) ≤ δ_stat + δ_str + (M₀ + Σ_{t<T} λ_t)·ρ̄ + L₀`. The per-round cover that
`guarantee_with_removal_stopped` takes as a premise is derived here from (H) and the kernel. -/
theorem capstone_with_removal [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq β]
    (Q : Process α) (μ : Measure (ℕ → α)) (hμ : IsPathLaw Q μ) (obs : α → β) (harm₁ harm₂ : List α → α → Bool)
    (P : Params n) (s₀ : KernelLimits.State n) (B : Broker n β) (scale : ℝ)
    (Yo : List β → β → ℝ) (lamo : List β → ℝ) (ρ δstat δstr : ℝ) (Gstr : List α → Bool)
    (γ ρk : ℝ) (A : List α → Finset (Fin n)) (att esc hm : List α → Fin n → ℝ) (own : List α → ℝ)
    (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρbar M₀ : ℝ) (T : ℕ)
    (hmn : P.m ≤ n) (hscale : 0 < scale) (hadm : ∀ o, ∀ e ∈ B.adm o, isRound e = false)
    (hacc : ∀ h, Reach Q h → (KernelLimits.run P s₀ (B.through (h.map obs))).isSome = true)
    (hpause : ∀ o, ρk < Panels3.betU Yo lamo δstat o → ∀ p, B.lim o p = 0)
    (hc : γ * ρk ≤ (P.c : ℝ) / scale) (hγ : 0 ≤ γ) (hρk0 : 0 ≤ ρk)
    (hδ0 : 0 < δstat) (hδ1 : δstat < 1)
    (hY : ∀ o y, 0 ≤ Yo o y ∧ Yo o y ≤ 1) (hlam' : ∀ o, 0 ≤ lamo o ∧ lamo o ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hmean : ∀ h, Reach Q h → ρ ≤ ∑ x, Q.law h x * Yo (h.map obs) (obs x))
    (hesc : ∀ h p, GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h → esc h p ≤ ρ)
    (hGstr : Gstr [] = true) (hstr : μ.real {ω | ∃ t, Gstr (pathHist ω (t + 1)) = false} ≤ δstr)
    (hA : ∀ h, GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h → (A h).card ≤ P.m)
    (hatt1 : ∀ h p, att h p ≤ 1) (hesc0 : ∀ h p, 0 ≤ esc h p)
    (hhm0 : ∀ h p, 0 ≤ hm h p)
    (hhm : ∀ h p, GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h →
      hm h p ≤ γ * B.exposure P s₀ (h.map obs) p)
    (hharm : ∀ h, Reach Q h → GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h →
      harmNext Q harm₂ h ≤ ∑ p ∈ A h, att h p * esc h p * hm h p + own h)
    (hown : ∀ h, GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h →
      own h ≤ ∑ p, (P.u p : ℝ) / scale * B.exposure P s₀ (h.map obs) p)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x)
    (hκ : ∀ t, 0 < κ t) (hρbar0 : 0 ≤ ρbar) (hρbar : ∀ t, η t / κ t ≤ ρbar)
    (hratio : ∀ h, Reach Q h → GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h →
      κ h.length * ∑ x, Q.law h x * nh h x ≤ η h.length * ∑ x, Q.law h x * nc h x)
    (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀)
    (hlives : ∀ h x, Reach Q (x :: h) → GuaranteeStopped.certHeld (capG obs Yo lamo ρ δstat Gstr) h → h.length < T →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range (h.length + 1), lam t) :
    μ.real {ω | ∃ t < T, (harm₁ (pathHist ω t) (ω t) || harm₂ (pathHist ω t) (ω t)) = true} ≤
      δstat + δstr + (M₀ + ∑ t ∈ Finset.range T, lam t) * ρbar + (s₀.remaining : ℝ) / scale := by
  have := isProbabilityMeasure_of_isPathLaw Q μ hμ
  set G := capG obs Yo lamo ρ δstat Gstr with hGdef
  obtain ⟨hst0, hville⟩ := capstone_ville Q obs Yo lamo ρ δstat hδ0 hδ1 hY hlam' hρ0 hmean
  have hG : G [] = true := by simp only [hGdef, capG, hst0, hGstr, Bool.and_self]
  have hcard : P.m ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hmn
  have he0 : ∀ o p, 0 ≤ B.exposure P s₀ o p := fun o p => by
    unfold Broker.exposure
    cases KernelLimits.run P s₀ (B.through o) with
    | none => exact le_rfl
    | some s => exact Nat.cast_nonneg _
  have hcover : ∀ h, Reach Q h → GuaranteeStopped.certHeld G h →
      harmNext Q harm₂ h ≤ (B.al (h.map obs) : ℝ) / scale := by
    intro h hr hh
    set e := B.exposure P s₀ (h.map obs) with he
    have hterm : ∀ p ∈ A h, att h p * esc h p * hm h p ≤ γ * ρk * e p := by
      intro p _
      by_cases hU : Panels3.betU Yo lamo δstat (h.map obs) ≤ ρk
      · have hst : certStat obs Yo lamo ρ δstat h = true := by
          have := certHeld_last G h hh
          simp only [hGdef, capG, Bool.and_eq_true] at this
          exact this.1
        have hge := Panels3.p719_betU_ge Yo lamo hY hlam' δstat ρ hρ1 (h.map obs)
          (certStat_clean obs Yo lamo ρ δstat h hst)
        have h1 : esc h p ≤ ρk := by linarith [hesc h p hh]
        have h2 := hhm h p hh
        have h3 : att h p * esc h p ≤ 1 * ρk :=
          mul_le_mul (hatt1 h p) h1 (hesc0 h p) zero_le_one
        calc att h p * esc h p * hm h p ≤ 1 * ρk * (γ * e p) :=
              mul_le_mul h3 h2 (hhm0 h p) (by linarith)
          _ = γ * ρk * e p := by ring
      · have hz := exposure_zero P s₀ B hadm (h.map obs) (hpause _ (lt_of_not_ge hU)) p
        have h2 := hhm h p hh
        rw [hz, mul_zero] at h2
        have : hm h p = 0 := le_antisymm h2 (hhm0 h p)
        rw [this, he, hz]
        simp
    have hsum : ∑ p ∈ A h, att h p * esc h p * hm h p ≤ γ * ρk * topSum P.m e := by
      calc ∑ p ∈ A h, att h p * esc h p * hm h p ≤ ∑ p ∈ A h, γ * ρk * e p := Finset.sum_le_sum hterm
        _ = γ * ρk * ∑ p ∈ A h, e p := by rw [Finset.mul_sum]
        _ ≤ γ * ρk * topSum P.m e :=
          mul_le_mul_of_nonneg_left (Ancestry.sum_le_topSum P.m hcard e (he0 _) (A h) (hA h hh))
            (mul_nonneg hγ hρk0)
    have hcap := capstone_cap P s₀ B scale γ ρk 0 hscale hadm (by simpa using hc) (h.map obs)
    simp only [hazard, zero_add, one_mul, sub_zero] at hcap
    calc harmNext Q harm₂ h ≤ ∑ p ∈ A h, att h p * esc h p * hm h p + own h := hharm h hr hh
      _ ≤ γ * ρk * topSum P.m e + ∑ p, (P.u p : ℝ) / scale * e p := add_le_add hsum (hown h hh)
      _ ≤ (B.al (h.map obs) : ℝ) / scale := by simpa [mul_comm] using hcap
  have hspend := capstone_spend Q obs P s₀ B scale hscale hadm hacc
  have hgr := GuaranteeStopped.guarantee_with_removal_stopped Q harm₁ harm₂ G ((s₀.remaining : ℝ) / scale)
    (fun h => (B.al (h.map obs) : ℝ) / scale) nh nc η κ lam ρbar M₀ T hcover (fun h hr _ => hspend h hr) hG hnh0
    hnh1 hnc0 hκ hρbar0 hρbar hratio hlam hM₀ hlives
  obtain ⟨m1, m2⟩ := measure_harmBy Q μ hμ (fun h x => harm₁ h x || harm₂ h x) G T
  obtain ⟨-, m3⟩ := measure_harmBy Q μ hμ harm₁ (certStat obs Yo lamo ρ δstat) T
  have hsub : {ω : ℕ → α | ∃ t < T, G (pathHist ω (t + 1)) = false} ⊆
      {ω | ∃ t < T, certStat obs Yo lamo ρ δstat (pathHist ω (t + 1)) = false} ∪
        {ω | ∃ t, Gstr (pathHist ω (t + 1)) = false} := by
    rintro ω ⟨t, htT, ht⟩
    simp only [hGdef, capG, Bool.and_eq_false_iff] at ht
    rcases ht with ht | ht
    · exact Or.inl ⟨t, htT, ht⟩
    · exact Or.inr ⟨t, ht⟩
  have hfs : failWithin Q (certStat obs Yo lamo ρ δstat) T [] ≤ δstat :=
    (failWithin_le_failEver Q _ T []).trans hville
  have hfail : failWithin Q G T [] ≤ δstat + δstr := by
    rw [← m2]
    refine le_trans (measureReal_mono hsub) (le_trans (measureReal_union_le _ _) ?_)
    rw [m3]
    linarith
  rw [m1]
  linarith

end Capstone

end Veil.Capstone
