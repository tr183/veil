/-
veil: the guarantee composed end to end on one probability space, and the kernel that runs natively (Theorem 5.1,
Corollary 5.2, Section 10's guarantee, Section 11; Section 12; Appendix D; supplement Sections S8 and S10). STATEMENTS,
5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Capstone.lean` repeats every definition and statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each proof with `sorry`.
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

/-- **The program's step is the kernel's.** For every parameter, state and event, `xstep` returns the state
`Veil.KernelLimits.step` returns, read by the program, and refuses exactly what it refuses. -/
theorem xstep_eq (P : Params n) (s : KernelLimits.State n) (e : KernelLimits.Event n) :
    xstep (toXParams P) (toXState s) (toXEvent e) = (KernelLimits.step P s e).map toXState := by
  sorry

/-- **The program's runs are the kernel's.** A trace is accepted by `xrun` exactly when `Veil.KernelLimits.run` accepts
it, with the same final state. -/
theorem xrun_eq (P : Params n) : ∀ (es : List (KernelLimits.Event n)) (s : KernelLimits.State n),
    xrun (toXParams P) (toXState s) (es.map toXEvent) = (KernelLimits.run P s es).map toXState := by
  sorry

/-- **The program's replay of an accepted trace.** If the kernel accepts a trace, the program's replay accepts every
event of it, and the state after its last event is the kernel's final state, read by the program. -/
theorem xreplay_accepted (P : Params n) : ∀ (es : List (KernelLimits.Event n)) (s s' : KernelLimits.State n),
    KernelLimits.run P s es = some s' →
      (∀ r ∈ xreplay (toXParams P) (toXState s) (es.map toXEvent), r.1 = true) ∧
      ∀ r ∈ (xreplay (toXParams P) (toXState s) (es.map toXEvent)).getLast?, r.2 = toXState s' := by
  sorry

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
  sorry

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

/-- **Spend, from the kernel.** If the kernel accepts the broker's trace through the round entered at every reachable
history, the allotments, in the unit `scale > 0`, meet the spend premise of Corollary 5.2's second form, from the
allowance `L₀ = remaining₀/scale`. -/
theorem capstone_spend {α : Type} [Fintype α] (Q : Process α) (obs : α → β) (P : Params n)
    (s₀ : KernelLimits.State n) (B : Broker n β) (scale : ℝ) (hscale : 0 < scale)
    (hadm : ∀ o, ∀ e ∈ B.adm o, isRound e = false)
    (hacc : ∀ h, Reach Q h → (KernelLimits.run P s₀ (B.through (h.map obs))).isSome = true) :
    ∀ h, Reach Q h → (B.al (h.map obs) : ℝ) / scale ≤
      remaining ((s₀.remaining : ℝ) / scale) (fun h' => (B.al (h'.map obs) : ℝ) / scale) h := by
  sorry

/-- **The round's certified hazard within its allotment, from the kernel.** Let the certified deliberate hazard per unit
of exposure, `γ·(s̄ + (1 − s̄)·ρ_k)`, be at most the kernel's `c` in the unit `scale`, and the parties' own hazards be
the kernel's `u p` in that unit. Then at every observed history the hazard of Proposition S10.1 at the exposures the
kernel admitted, `γ·ῑ·Top_m(e) + Σ_p u_p e_p`, is within the round's allotment `al o / scale`. -/
theorem capstone_cap (P : Params n) (s₀ : KernelLimits.State n) (B : Broker n β) (scale γ ρk sbar : ℝ)
    (hscale : 0 < scale) (hadm : ∀ o, ∀ e ∈ B.adm o, isRound e = false)
    (hc : γ * (sbar + (1 - sbar) * ρk) ≤ (P.c : ℝ) / scale) (o : List β) :
    hazard P.m (γ * (sbar + (1 - sbar) * ρk)) (fun p => (P.u p : ℝ) / scale) (B.exposure P s₀ o) ≤
      (B.al o : ℝ) / scale := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Capstone

end Veil.Capstone
