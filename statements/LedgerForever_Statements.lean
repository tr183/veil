/-
veil: the ledger and its cover over an unbounded horizon (Sections 2, 3 and 5; the guarantee displays of Sections 10
and 11; Appendix D; supplement Section S10). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/LedgerForever.lean` repeats every definition and statement word
for word. Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
Model: a process on a finite alphabet of round outcomes, as in `Veil.Ledger`; histories list outcomes newest first.
Every theorem of the package before this module bounds a chance within `T` rounds for each finite `T`. This module
states the bounds for `T = ∞` in two ways: on the tree, as the limit of the chances within `n` rounds (`harmEver`,
`failEver`), and on the space of infinite paths, for every probability measure whose finite-dimensional laws are those
of the process (`IsPathLaw`), where the limit is the measure of the event "a harm in some round" (`measure_harmEver`).
It also states what Section 5 leaves unproved or proves only in a special case: Corollary 5.2's first form from every
observed history and with failures charged round by round; Proposition S10.1 chained into Corollary 5.2's second
form; debits from qualified strata (Proposition 5.6(3)); Proposition 5.6; Proposition 5.3(4) for schedules that never
end; Proposition 5.4(1) at the level of the game, with a horizon that may be infinite, and 5.4(3); the allowance over a
set of laws; and the numbers of these passages.
-/
import Veil.Measured
import Veil.Effects
import Veil.GuaranteeStopped
import Veil.Continuation
import Veil.Spillover

open scoped BigOperators ENNReal NNReal Topology

open Filter MeasureTheory

namespace Veil.LedgerForever

open Veil

noncomputable section

/-! ## A. Theorem 5.1 for `T = ∞`, on the tree -/

section Tree

variable {α : Type} [Fintype α]

/-- (definition) The chance, from history `h`, of a harm in some round, ever: the supremum over `n` of the chance of a
harm within `n` rounds. The chances rise with `n` and stay at most one, so it is also their limit
(`tendsto_harmWithin`). -/
def harmEver (P : Process α) (harm : List α → α → Bool) (h : List α) : ℝ :=
  ⨆ n, harmWithin P harm n h

/-- (definition) The chance, from history `h`, that the certificate event `G` fails after some round, ever. -/
def failEver (P : Process α) (G : List α → Bool) (h : List α) : ℝ :=
  ⨆ n, failWithin P G n h

/-- **The chance ever is the limit of the chances within `n` rounds.** From every history, the chance of a harm within
`n` rounds tends to `harmEver` as `n` grows, and the chance that the certificate fails within `n` rounds tends to
`failEver`. -/
theorem tendsto_harmWithin (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (h : List α) :
    Tendsto (fun n => harmWithin P harm n h) atTop (𝓝 (harmEver P harm h)) ∧
      Tendsto (fun n => failWithin P G n h) atTop (𝓝 (failEver P G h)) := by
  sorry

/-- **Theorem 5.1 for `T = ∞` (the ledger, ever).** Under cover and spend, as in `Veil.ledger`, from every reachable
history `h` at which the certificates hold, the chance of a severe harm in some round, ever, is at most the chance that
the certificates fail after some round, ever, plus what remains of the allowance at `h`. -/
theorem ledger_ever (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h) :
    ∀ h, Reach P h → G h = true → harmEver P harm h ≤ failEver P G h + remaining L₀ a h := by
  sorry

/-- **Theorem 5.1's display for `T = ∞`.** Under cover and spend, with the certificates holding at the start,
`Pr(severe harm ever) ≤ Pr(G fails ever) + L₀`, and so `≤ δ + L₀` whenever `Pr(G fails ever) ≤ δ`. -/
theorem ledger_root_ever (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (L₀ δ : ℝ)
    (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h)
    (hG : G [] = true) (hδ : failEver P G [] ≤ δ) :
    harmEver P harm [] ≤ failEver P G [] + L₀ ∧ harmEver P harm [] ≤ δ + L₀ := by
  sorry

/-- **Theorem 5.1 with failures charged round by round, for `T = ∞`.** Under the premises of `Veil.ledger_total`, if
the charges `δ_t` have a finite sum, the chance of a severe harm ever is at most `δ_0 + δ_1 + … + L₀`. -/
theorem ledger_total_ever (P : Process α) (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
    (a : List α → ℝ) (ε : ℕ → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h)
    (hε0 : ∀ t, 0 ≤ ε t)
    (hε : ∀ h, Reach P h → G h = true → failNext P G h ≤ ε h.length)
    (hsum : Summable ε) (hG : G [] = true) :
    harmEver P harm [] ≤ (∑' t, ε t) + L₀ := by
  sorry

end Tree

/-! ## B. The same bounds on the space of infinite paths -/

section Paths

variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- (definition) The history, newest outcome first, of the first `t` rounds of the infinite path `ω`. -/
def pathHist (ω : ℕ → α) : ℕ → List α
  | 0 => []
  | t + 1 => ω t :: pathHist ω t

/-- (definition) `μ` is a law of the paths of the process `P`: for every history `h`, the chance that a path begins
with `h` is the chance of `h` under `P` (the product of the laws along it, `Veil.Measured.mass`). Such a measure exists
for every process (Ionescu-Tulcea); this module does not need to construct it. -/
def IsPathLaw (P : Process α) (μ : Measure (ℕ → α)) : Prop :=
  ∀ h : List α, μ {ω | pathHist ω h.length = h} = ENNReal.ofReal (Measured.mass P h)

/-- **The chance within `T` rounds is the measure of an event of the paths.** If `μ` is a law of the paths of `P`, the
chance of a harm within `T` rounds is the measure of the paths with a harm in one of rounds `0, …, T − 1`, and the
chance that the certificate fails within `T` rounds is the measure of the paths on which `G` fails after one of them. -/
theorem measure_harmBy (P : Process α) (μ : Measure (ℕ → α)) (hμ : IsPathLaw P μ) (harm : List α → α → Bool)
    (G : List α → Bool) (T : ℕ) :
    μ.real {ω | ∃ t < T, harm (pathHist ω t) (ω t) = true} = harmWithin P harm T [] ∧
      μ.real {ω | ∃ t < T, G (pathHist ω (t + 1)) = false} = failWithin P G T [] := by
  sorry

/-- **The chance ever is the measure of the event "in some round", ever.** If `μ` is a law of the paths of `P`, the
measure of the paths with a harm in some round is `harmEver P harm []`, and the measure of the paths on which the
certificate fails after some round is `failEver P G []`. -/
theorem measure_harmEver (P : Process α) (μ : Measure (ℕ → α)) (hμ : IsPathLaw P μ) (harm : List α → α → Bool)
    (G : List α → Bool) :
    μ.real {ω | ∃ t, harm (pathHist ω t) (ω t) = true} = harmEver P harm [] ∧
      μ.real {ω | ∃ t, G (pathHist ω (t + 1)) = false} = failEver P G [] := by
  sorry

/-- **Theorem 5.1 for `T = ∞`, on the paths.** Let `μ` be a law of the paths of the process. Under cover and spend,
with the certificates holding at the start, the chance of a severe harm in some round, ever, is at most the chance
that the certificates fail after some round, ever, plus `L₀`; and so at most `δ + L₀` when that chance is at most
`δ`. -/
theorem ledger_paths (P : Process α) (μ : Measure (ℕ → α)) (hμ : IsPathLaw P μ) (harm : List α → α → Bool)
    (G : List α → Bool) (L₀ δ : ℝ) (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h)
    (hG : G [] = true) (hδ : μ.real {ω | ∃ t, G (pathHist ω (t + 1)) = false} ≤ δ) :
    μ.real {ω | ∃ t, harm (pathHist ω t) (ω t) = true} ≤
        μ.real {ω | ∃ t, G (pathHist ω (t + 1)) = false} + L₀ ∧
      μ.real {ω | ∃ t, harm (pathHist ω t) (ω t) = true} ≤ δ + L₀ := by
  sorry

end Paths

/-! ## C. Corollary 5.2 for `T = ∞`, and the guarantee display -/

section Observed

variable {α : Type} [Fintype α]

/-- **Corollary 5.2, second form, for `T = ∞`.** Under the premises of `Veil.Measured.ledger_joint_cover` (cover of
the joint event given what the bottleneck observes, spend along every reachable history), the chance of a severe harm
ever is at most the chance that the certificates fail ever plus `L₀`. -/
theorem ledger_joint_cover_ever {β : Type} [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List β → ℝ)
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) :
    harmEver P harm [] ≤ failEver P G [] + L₀ := by
  sorry

/-- **The guarantee (Section 10, "The guarantee"), with the allotments summed.** On the world's histories, with the
allotments `a ≥ 0` functions of what the bottleneck observes, cover of the joint event, spend along every path, and
`Pr(G fails ever) ≤ δ`, `δ + L₀ ≤ ε`: for every `T`, the chance of a severe harm by `T` is at most the chance that the
certificates fail by `T` plus `Σ_{t<T} E[a_t]` (the allotments, which may depend on the path, in expectation), and that
is at most `ε`; and so for the chance of a harm ever, which is at most `Pr(G fails ever) + Σ_t E[a_t]`, with
`Σ_t E[a_t] ≤ L₀`. -/
theorem guarantee_display {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (harm : List α → α → Bool)
    (G : List α → Bool) (L₀ δ ε : ℝ) (a : List β → ℝ) (ha0 : ∀ o, 0 ≤ a o)
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) (hδ : failEver P G [] ≤ δ) (hε : δ + L₀ ≤ ε) :
    (∀ T, harmWithin P harm T [] ≤
        failWithin P G T [] + ∑ t ∈ Finset.range T, Measured.extMean P t [] (fun h => a (h.map obs)) ∧
      failWithin P G T [] + ∑ t ∈ Finset.range T, Measured.extMean P t [] (fun h => a (h.map obs)) ≤ ε) ∧
    harmEver P harm [] ≤ failEver P G [] + ∑' t, Measured.extMean P t [] (fun h => a (h.map obs)) ∧
    ∑' t, Measured.extMean P t [] (fun h => a (h.map obs)) ≤ L₀ ∧ harmEver P harm [] ≤ ε := by
  sorry

/-- **The guarantee with a schedule fixed in advance.** If the allotment depends only on the round, `a o = s |o|`, the
display holds as printed: `Pr(severe harm by T) ≤ Pr(G fails by T) + Σ_{t<T} s t ≤ ε`, and ever,
`Pr(severe harm ever) ≤ Pr(G fails ever) + Σ_t s t ≤ ε`. -/
theorem guarantee_display_schedule {β : Type} [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (L₀ δ ε : ℝ) (s : ℕ → ℝ) (hs0 : ∀ t, 0 ≤ s t)
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ s o.length * Measured.obsMass P obs t o)
    (hspend : ∀ h, Reach P h → s (h.map obs).length ≤ remaining L₀ (fun h' => s (h'.map obs).length) h)
    (hG : G [] = true) (hδ : failEver P G [] ≤ δ) (hε : δ + L₀ ≤ ε) :
    (∀ T, harmWithin P harm T [] ≤ failWithin P G T [] + ∑ t ∈ Finset.range T, s t ∧
      failWithin P G T [] + ∑ t ∈ Finset.range T, s t ≤ ε) ∧
    harmEver P harm [] ≤ failEver P G [] + ∑' t, s t ∧ harmEver P harm [] ≤ ε := by
  sorry

/-- **The guarantee with δ split (Section 11, "Two jobs for δ").** Under the premises of `guarantee_display`, if the
chance that the certificates fail ever is at most `δ_stat + δ_str`, then `Pr(severe harm ever) ≤ Σ_t E[a_t] + δ_stat
+ δ_str`. -/
theorem guarantee_split_ever {β : Type} [DecidableEq β] (P : Process α) (obs : α → β) (harm : List α → α → Bool)
    (G : List α → Bool) (L₀ δstat δstr : ℝ) (a : List β → ℝ) (ha0 : ∀ o, 0 ≤ a o)
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) (hδ : failEver P G [] ≤ δstat + δstr) :
    harmEver P harm [] ≤ (∑' t, Measured.extMean P t [] (fun h => a (h.map obs))) + δstat + δstr := by
  sorry

/-- **Corollary 5.2, first form, from every observed history.** Under the premises of `Veil.Effects.ledger_observed`,
at every observed history `hy` of positive chance at which the certificates hold, the chance, given `hy`, of a severe
harm within the next `n` rounds is at most the chance, given `hy`, that the certificates fail within them plus what
remains of the allowance at `hy`. -/
theorem ledger_observed_from {β : Type} [Fintype β] (P : Process α) (obs : α → β)
    (harmY : List β → β → Bool) (GY : List β → Bool) (L₀ : ℝ) (a : List β → ℝ)
    (hcover : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true →
      Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
        harmNext P (fun h x => harmY (h.map obs) (obs x)) hx) hy ≤
        a hy * Effects.fiberSum obs (Effects.pathWeight P) hy)
    (hspend : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true → a hy ≤ remaining L₀ a hy)
    (n : ℕ) (hy : List β) (hpos : 0 < Effects.fiberSum obs (Effects.pathWeight P) hy) (hGy : GY hy = true) :
    Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
        harmWithin P (fun h x => harmY (h.map obs) (obs x)) n hx) hy /
        Effects.fiberSum obs (Effects.pathWeight P) hy ≤
      Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
        failWithin P (fun h => GY (h.map obs)) n hx) hy / Effects.fiberSum obs (Effects.pathWeight P) hy +
        remaining L₀ a hy := by
  sorry

/-- **Corollary 5.2, first form, for `T = ∞`.** Under the premises of `Veil.Effects.ledger_observed`, the chance of a
severe harm ever is at most the chance that the certificates fail ever plus `L₀`. -/
theorem ledger_observed_ever {β : Type} [Fintype β] (P : Process α) (obs : α → β)
    (harmY : List β → β → Bool) (GY : List β → Bool) (L₀ : ℝ) (a : List β → ℝ)
    (hcover : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true →
      Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
        harmNext P (fun h x => harmY (h.map obs) (obs x)) hx) hy ≤
        a hy * Effects.fiberSum obs (Effects.pathWeight P) hy)
    (hspend : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true → a hy ≤ remaining L₀ a hy)
    (hG : GY [] = true) :
    harmEver P (fun h x => harmY (h.map obs) (obs x)) [] ≤ failEver P (fun h => GY (h.map obs)) [] + L₀ := by
  sorry

/-- **Corollary 5.2, first form, with failures charged round by round.** Under the premises of
`Veil.Effects.ledger_observed`, if moreover, at every observed history of positive chance at which the certificates
hold, the chance given it that the certificates fail in the next round is at most `δ_t` (`t` its length, `δ_t ≥ 0`),
then `Pr(severe harm by T) ≤ δ_0 + … + δ_{T−1} + L₀` for every `T`, and, if the `δ_t` have a finite sum,
`Pr(severe harm ever) ≤ Σ_t δ_t + L₀`. -/
theorem ledger_observed_total {β : Type} [Fintype β] (P : Process α) (obs : α → β)
    (harmY : List β → β → Bool) (GY : List β → Bool) (L₀ : ℝ) (a : List β → ℝ) (δ : ℕ → ℝ)
    (hcover : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true →
      Effects.fiberSum obs (fun hx => Effects.pathWeight P hx *
        harmNext P (fun h x => harmY (h.map obs) (obs x)) hx) hy ≤
        a hy * Effects.fiberSum obs (Effects.pathWeight P) hy)
    (hspend : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true → a hy ≤ remaining L₀ a hy)
    (hδ0 : ∀ t, 0 ≤ δ t)
    (hδ : ∀ hy, 0 < Effects.fiberSum obs (Effects.pathWeight P) hy → GY hy = true →
      Effects.fiberSum obs (fun hx => Effects.pathWeight P hx * failNext P (fun h => GY (h.map obs)) hx) hy ≤
        δ hy.length * Effects.fiberSum obs (Effects.pathWeight P) hy)
    (hG : GY [] = true) :
    (∀ T, harmWithin P (fun h x => harmY (h.map obs) (obs x)) T [] ≤ (∑ t ∈ Finset.range T, δ t) + L₀) ∧
      (Summable δ → harmEver P (fun h x => harmY (h.map obs) (obs x)) [] ≤ (∑' t, δ t) + L₀) := by
  sorry

end Observed

/-! ## D. The guarantee with removal for `T = ∞` -/

section Removal

variable {α : Type} [Fintype α]

/-- **The guarantee with removal, ever (Section 10; Proposition 10.5).** Under the premises of
`Veil.Guarantee.guarantee_with_removal`, with the lives bound asked along every reachable history and the lives added
over all time, `Σ_t λ_t`, finite: the chance of a severe harm ever is at most the chance that the certificates fail
ever, plus `(M₀ + Σ_t λ_t)·ρ`, plus `L₀`. -/
theorem guarantee_with_removal_ever (P : Process α) (harm₁ harm₂ : List α → α → Bool) (G : List α → Bool)
    (L₀ : ℝ) (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h)
    (hG : G [] = true)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x)
    (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ) (hρ : ∀ t, η t / κ t ≤ ρ)
    (hratio : ∀ h, Reach P h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
    (hlam : ∀ t, 0 ≤ lam t) (hsum : Summable lam)
    (hlives : ∀ h, Reach P h → catchesAlong nc h ≤ M₀ + ∑ t ∈ Finset.range h.length, lam t) :
    harmEver P (fun h x => harm₁ h x || harm₂ h x) [] ≤ failEver P G [] + (M₀ + ∑' t, lam t) * ρ + L₀ := by
  sorry

/-- **The guarantee with removal, stopped at the certificate's first failure, ever.** Under the premises of
`Veil.GuaranteeStopped.guarantee_with_removal_stopped`, with the lives bound asked through every round that follows a
history at which the certificate has held, and `Σ_t λ_t` finite: `Pr(severe harm ever) ≤ Pr(G fails ever) +
(M₀ + Σ_t λ_t)·ρ + L₀`. -/
theorem guarantee_with_removal_stopped_ever (P : Process α) (harm₁ harm₂ : List α → α → Bool)
    (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (nh nc : List α → α → ℝ) (η κ lam : ℕ → ℝ) (ρ M₀ : ℝ)
    (hcover : ∀ h, Reach P h → GuaranteeStopped.certHeld G h → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → GuaranteeStopped.certHeld G h → a h ≤ remaining L₀ a h)
    (hG : G [] = true)
    (hnh0 : ∀ h x, 0 ≤ nh h x) (hnh1 : ∀ h x, harm₁ h x = true → 1 ≤ nh h x) (hnc0 : ∀ h x, 0 ≤ nc h x)
    (hκ : ∀ t, 0 < κ t) (hρ0 : 0 ≤ ρ) (hρ : ∀ t, η t / κ t ≤ ρ)
    (hratio : ∀ h, Reach P h → GuaranteeStopped.certHeld G h →
      κ h.length * ∑ x, P.law h x * nh h x ≤ η h.length * ∑ x, P.law h x * nc h x)
    (hlam : ∀ t, 0 ≤ lam t) (hM₀ : 0 ≤ M₀) (hsum : Summable lam)
    (hlives : ∀ h x, Reach P (x :: h) → GuaranteeStopped.certHeld G h →
      catchesAlong nc (x :: h) ≤ M₀ + ∑ t ∈ Finset.range (h.length + 1), lam t) :
    harmEver P (fun h x => harm₁ h x || harm₂ h x) [] ≤ failEver P G [] + (M₀ + ∑' t, lam t) * ρ + L₀ := by
  sorry

/-- **The guarantee in the form `η/(η + κ)`, ever (Proposition 7.20, part 3).** Under the premises of
`Veil.GuaranteeStopped.guarantee_one_identity_per_deposit`, with the deposits the adversary can lose over all time
indexed by a finite type `ι` (its lives over all time, `M₀ + Σ_t M⁺_t`, finite): the chance ever of a harm by an
identity whose deposit is not yet forfeited, or of a harm of the other kind, is at most `Pr(G fails ever) + |ι|·ρ +
L₀`. -/
theorem guarantee_one_identity_per_deposit_ever {ι : Type} [Fintype ι] (P : Process α)
    (harm caught : ι → List α → α → Bool) (harm₂ : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ)
    (a : List α → ℝ) (η κ : ℕ → ℝ) (ρ : ℝ)
    (hcover : ∀ h, Reach P h → GuaranteeStopped.certHeld G h → harmNext P harm₂ h ≤ a h)
    (hspend : ∀ h, Reach P h → GuaranteeStopped.certHeld G h → a h ≤ remaining L₀ a h)
    (hG : G [] = true)
    (hη : ∀ t, 0 ≤ η t) (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ)
    (hratio : ∀ c h, Reach P h → GuaranteeStopped.certHeld G h → GuaranteeStopped.forfeited (caught c) h = false →
      κ h.length * raceHarmNext P.law (harm c) h ≤ η h.length * raceCatchNext P.law (harm c) (caught c) h) :
    harmEver P
        (fun h x => decide (∃ c, GuaranteeStopped.forfeited (caught c) h = false ∧ harm c h x = true) || harm₂ h x)
        [] ≤ failEver P G [] + (Fintype.card ι : ℝ) * ρ + L₀ := by
  sorry

end Removal

/-! ## E. Proposition S10.1 chained into Corollary 5.2's second form -/

section Chain

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- **Proposition S10.1 chained into Corollary 5.2 (second form).** The world is a process on a finite alphabet; the
bottleneck sees `obs` of each outcome, and chooses the exposures `e o` and holds records `u o` as functions of what
it has seen. At each world history `h` (which includes everything the adversary knows), the next round is blind or
not (`blind h`), the adversary holds the parties `A h`, attempts through party `p` with chance `att h p ∈ [0, 1]`, its
attempt escapes with chance `esc h p ∈ [0, 1]` (at most `ρ_k` where the certificates hold and the round is not
blind), and an escape harms with chance `hm h p ≤ γ·e p`; the parties' own term is `own h`. Suppose that where the
certificates hold the adversary holds at most `m` parties and the chance of a harm through the bottleneck is at most
the union bound over its parties plus the own term; that, given each observed history, the round is blind while the
certificates hold with chance at most `s̄`, and the own term while they hold averages to at most `Σ_p u p·e p`. Then,
given each observed history, the chance that the certificates hold and the next round brings a harm is at most the
certified hazard `γ·ῑ·Top_m(e) + Σ_p u p·e p` with `ῑ = s̄ + (1 − s̄)ρ_k` (the cover premise of Corollary 5.2's second
form, derived, not assumed); and if the allotments cover that hazard and are spent along every path from `L₀`,
`Pr(severe harm by T) ≤ Pr(G fails by T) + L₀` for every `T`, and `Pr(severe harm ever) ≤ Pr(G fails ever) + L₀`,
whatever the adversary foresees. -/
theorem foresight_chain {β : Type} [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List β → ℝ) (m : ℕ) (γ ρk sbar : ℝ)
    (u e : List β → ι → ℝ) (blind : List α → Bool) (A : List α → Finset ι) (att esc hm : List α → ι → ℝ)
    (own : List α → ℝ)
    (hm_le : m ≤ Fintype.card ι) (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρk) (hρ1 : ρk ≤ 1) (he : ∀ o p, 0 ≤ e o p)
    (hs : ∀ (t : ℕ) (o : List β), ∑ f : Fin t → α, (if (List.ofFn f).map obs = o then
        Measured.mass P (List.ofFn f) * (if blind (List.ofFn f) && G (List.ofFn f) then 1 else 0) else 0) ≤
        sbar * Measured.obsMass P obs t o)
    (hA : ∀ h, G h = true → (A h).card ≤ m)
    (hatt0 : ∀ h p, 0 ≤ att h p) (hatt1 : ∀ h p, att h p ≤ 1)
    (hesc0 : ∀ h p, 0 ≤ esc h p) (hesc1 : ∀ h p, esc h p ≤ 1)
    (hdraw : ∀ h p, G h = true → blind h = false → esc h p ≤ ρk)
    (hhm0 : ∀ h p, 0 ≤ hm h p) (hhm : ∀ h p, G h = true → hm h p ≤ γ * e (h.map obs) p)
    (hharm : ∀ h, Reach P h → G h = true →
      harmNext P harm h ≤ ∑ p ∈ A h, att h p * esc h p * hm h p + own h)
    (hown : ∀ (t : ℕ) (o : List β), ∑ f : Fin t → α, (if (List.ofFn f).map obs = o then
        Measured.mass P (List.ofFn f) * (if G (List.ofFn f) then own (List.ofFn f) else 0) else 0) ≤
        (∑ p, u o p * e o p) * Measured.obsMass P obs t o)
    (hcap : ∀ o, hazard m (γ * (sbar + (1 - sbar) * ρk)) (u o) (e o) ≤ a o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) :
    (∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤
      hazard m (γ * (sbar + (1 - sbar) * ρk)) (u o) (e o) * Measured.obsMass P obs t o) ∧
    (∀ T, harmWithin P harm T [] ≤ failWithin P G T [] + L₀) ∧
    harmEver P harm [] ≤ failEver P G [] + L₀ := by
  sorry

end Chain

/-! ## F. Debits from qualified strata (Section 5; Proposition 5.6(3); Appendix D, round 3) -/

section Strata

/-- **Debits from qualified strata, one round.** Given what the bottleneck has observed, let the round's outcomes `ω`
have weights `P ω`, let `Z ω` be the stratum (finitely many), and `j ω` the chance that the certificates hold and the
round brings a severe harm. Suppose that in each stratum `z` the evidence supports `u z` (stated without division: the
joint chance in the stratum is at most `u z` times the stratum's chance), and that the law of the stratum lies in a set
`W` of laws fixed by the same evidence. Then any debit `a` with `a ≥ Σ_z w_z u_z` for every `w ∈ W` (that is,
`a ≥ sup_{w ∈ W} Σ_z w_z u_z`) covers the round: `Σ_ω P ω · j ω ≤ a`. -/
theorem strata_debit_round {Ω ζ : Type} [Fintype Ω] [Fintype ζ] [DecidableEq ζ] (P : Ω → ℝ) (Z : Ω → ζ)
    (j : Ω → ℝ) (u : ζ → ℝ) (W : Set (ζ → ℝ)) (a : ℝ)
    (hz : ∀ z, ∑ ω, (if Z ω = z then P ω * j ω else 0) ≤ u z * ∑ ω, (if Z ω = z then P ω else 0))
    (hW : (fun z => ∑ ω, if Z ω = z then P ω else 0) ∈ W)
    (ha : ∀ w ∈ W, ∑ z, w z * u z ≤ a) :
    ∑ ω, P ω * j ω ≤ a := by
  sorry

variable {α : Type} [Fintype α]

/-- **Debits from qualified strata (Section 5), on the world's histories.** Let the stratum of round `t` be `Z h`, a
function of the world's history `h` before the round (finitely many values), which the bottleneck need not see. Suppose
that, given each observed history `o` and stratum `z`, the chance that the certificates hold and the next round brings
a severe harm is at most `u o z` (which may depend on the action the bottleneck selects at `o`; `u o z = 1` for a stratum
the evidence does not support; stated without division), that whenever `o` has positive chance the law of the stratum
given `o` lies in the set `W o`, and that the debit `a o` is at least `Σ_z w_z·u o z` for every `w ∈ W o`. Then the
debits meet the cover premise of Corollary 5.2's second form; with spend along every path, they compose through it:
`Pr(severe harm by T) ≤ Pr(G fails by T) + L₀` for every `T`, and ever. -/
theorem strata_ledger {ζ β : Type} [Fintype ζ] [DecidableEq ζ] [DecidableEq β] (P : Process α) (obs : α → β)
    (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (Z : List α → ζ) (u : List β → ζ → ℝ)
    (W : List β → Set (ζ → ℝ)) (a : List β → ℝ)
    (hz : ∀ (t : ℕ) (o : List β) (z : ζ),
      ∑ f : Fin t → α, (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then Measured.mass P (List.ofFn f) *
        (if G (List.ofFn f) then harmNext P harm (List.ofFn f) else 0) else 0) ≤
      u o z * ∑ f : Fin t → α, (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
        Measured.mass P (List.ofFn f) else 0))
    (hW : ∀ (t : ℕ) (o : List β), 0 < Measured.obsMass P obs t o →
      (fun z => (∑ f : Fin t → α, if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
        Measured.mass P (List.ofFn f) else 0) / Measured.obsMass P obs t o) ∈ W o)
    (ha : ∀ o, ∀ w ∈ W o, ∑ z, w z * u o z ≤ a o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) :
    (∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o) ∧
    (∀ T, harmWithin P harm T [] ≤ failWithin P G T [] + L₀) ∧
    harmEver P harm [] ≤ failEver P G [] + L₀ := by
  sorry

/-- **Debits from qualified strata, as Section 5 now states them (estimated set, strata of positive chance).** As
`strata_ledger`, with two changes. The stratum bound is asked only of strata of positive chance given `o`, as a
conditional chance: `Pr(S ∩ G | o, Z = z) ≤ u o z` where `Pr(Z = z | o) > 0`. The set `W o` may be estimated and miss
the law of the stratum: the event that it holds is part of the certificate event, that is, wherever the law of the
stratum given an observed history `o` of positive chance lies outside `W o`, the certificates fail at every world
history seen as `o` (its failure is then charged in the failure term, `δ_stat`). With debits `a o ≥ 0`, at least
`Σ_z w_z·u o z` for every `w ∈ W o`, the debits meet the cover premise of Corollary 5.2's second form, and with spend
along every path they compose through it: `Pr(severe harm by T) ≤ Pr(G fails by T) + L₀` for every `T`, and ever. -/
theorem strata_ledger_estimated {ζ β : Type} [Fintype ζ] [DecidableEq ζ] [DecidableEq β] (P : Process α)
    (obs : α → β) (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (Z : List α → ζ) (u : List β → ζ → ℝ)
    (W : List β → Set (ζ → ℝ)) (a : List β → ℝ)
    (hz : ∀ (t : ℕ) (o : List β) (z : ζ),
      0 < ∑ f : Fin t → α, (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
        Measured.mass P (List.ofFn f) else 0) →
      (∑ f : Fin t → α, (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then Measured.mass P (List.ofFn f) *
        (if G (List.ofFn f) then harmNext P harm (List.ofFn f) else 0) else 0)) /
      (∑ f : Fin t → α, (if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
        Measured.mass P (List.ofFn f) else 0)) ≤ u o z)
    (hWG : ∀ (t : ℕ) (o : List β), 0 < Measured.obsMass P obs t o →
      (fun z => (∑ f : Fin t → α, if (List.ofFn f).map obs = o ∧ Z (List.ofFn f) = z then
        Measured.mass P (List.ofFn f) else 0) / Measured.obsMass P obs t o) ∉ W o →
      ∀ f : Fin t → α, (List.ofFn f).map obs = o → G (List.ofFn f) = false)
    (ha0 : ∀ o, 0 ≤ a o)
    (ha : ∀ o, ∀ w ∈ W o, ∑ z, w z * u o z ≤ a o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) :
    (∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harm G t o ≤ a o * Measured.obsMass P obs t o) ∧
    (∀ T, harmWithin P harm T [] ≤ failWithin P G T [] + L₀) ∧
    harmEver P harm [] ≤ failEver P G [] + L₀ := by
  sorry

/-- **An unsupported stratum is charged its whole weight.** If the evidence does not support the stratum `z₀`
(`u z₀ = 1`) and every bound is nonnegative, then for every law `w ≥ 0` of the strata the debit `Σ_z w_z u_z` is at
least the stratum's weight `w z₀`. -/
theorem unsupported_debit_ge {ζ : Type} [Fintype ζ] (u w : ζ → ℝ) (z₀ : ζ) (hu : u z₀ = 1)
    (hu0 : ∀ z, 0 ≤ u z) (hw0 : ∀ z, 0 ≤ w z) :
    w z₀ ≤ ∑ z, w z * u z := by
  sorry

end Strata

/-! ## G. Proposition 5.6: the procedure actually selected -/

section Selected

variable {X O : Type} [Fintype X]

/-- **Proposition 5.6(2).** Cases `x` have weights `P x ≥ 0`; the bottleneck observes `o x` and assigns the case to
procedure `π (o x)` among `K`; `f k x` says whether procedure `k` fails on `x`. The assignment fails with chance at most
the sum of the procedures' failure rates on the whole population: `F ≤ Σ_k Pr(f_k = 1)`, for every assignment. -/
theorem assignment_le_sum (K : ℕ) (P : X → ℝ) (o : X → O) (π : O → Fin K) (f : Fin K → X → Bool)
    (hP : ∀ x, 0 ≤ P x) :
    ∑ x, P x * (if f (π (o x)) x then 1 else 0) ≤ ∑ k, ∑ x, P x * (if f k x then 1 else 0) := by
  sorry

/-- **Proposition 5.6(3).** If, for every observed value `v` of positive chance, the procedure selected at `v` fails
there with chance at most `u v` given `v` (stated without division), then `F ≤ Σ_v Pr(o = v)·u v`; and if `u v ≤ M`
for every observed value of positive chance, that is at most `M`. -/
theorem assignment_selected [Fintype O] [DecidableEq O] (K : ℕ) (P : X → ℝ) (o : X → O) (π : O → Fin K)
    (f : Fin K → X → Bool) (u : O → ℝ) (M : ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
    (hu : ∀ v, 0 < ∑ x, (if o x = v then P x else 0) →
      ∑ x, (if o x = v then P x * (if f (π v) x then 1 else 0) else 0) ≤ u v * ∑ x, (if o x = v then P x else 0))
    (hM : ∀ v, 0 < ∑ x, (if o x = v then P x else 0) → u v ≤ M) :
    ∑ x, P x * (if f (π (o x)) x then 1 else 0) ≤ ∑ v, (∑ x, (if o x = v then P x else 0)) * u v ∧
      ∑ v, (∑ x, (if o x = v then P x else 0)) * u v ≤ M := by
  sorry

/-- **Proposition 5.6(1).** Bounds `Pr(f_k = 1) ≤ r` for every procedure do not give `F ≤ r`: for every `K ≥ 1` and
every `r ≥ 0` with `K·r ≤ 1` there are cases with a law, an observation, an assignment and failures with
`Pr(f_k = 1) = r` for every `k` and `F = K·r`. -/
theorem component_bounds_insufficient (K : ℕ) (hK : 0 < K) (r : ℝ) (hr : 0 ≤ r) (hKr : (K : ℝ) * r ≤ 1) :
    ∃ (P : Fin (K + 1) → ℝ) (o : Fin (K + 1) → Fin (K + 1)) (π : Fin (K + 1) → Fin K)
      (f : Fin K → Fin (K + 1) → Bool),
      (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧ (∀ k, ∑ x, P x * (if f k x then 1 else 0) = r) ∧
        ∑ x, P x * (if f (π (o x)) x then 1 else 0) = K * r := by
  sorry

end Selected

/-! ## H. Proposition 5.3(4) for schedules that never end -/

section Schedules

open Veil.Viability

/-- (definition) The commitment game of `Veil.Viability.commitGame` with schedules that never end. The world state `r`
gives the hazard that decisions already issued will carry in each coming round, `r k` in the `k`-th; an action issues
new decisions with schedule `d` from the menu, finitely many choices (the schedule `0` issues nothing, the pause). The
round's certified hazard is what both carry in it, and the next world state is what both carry afterwards. -/
def seqGame (menu : (ℕ → ℝ≥0) → Finset (ℕ → ℝ≥0)) : LedgerGame (ℕ → ℝ≥0) (ℕ → ℝ≥0) where
  acts := menu
  next r d := {fun k => r (k + 1) + d (k + 1)}
  hazard r d := r 0 + d 0

/-- **Proposition 5.3(4), schedules that never end.** With the pause on every menu, the ledger state `(r, ℓ)` is
viable exactly when the outstanding hazards summed over every coming round, `Σ_k r_k` (which may be infinite), are
within what remains. -/
theorem seq_viable_iff (menu : (ℕ → ℝ≥0) → Finset (ℕ → ℝ≥0)) (hpause : ∀ r, (0 : ℕ → ℝ≥0) ∈ menu r)
    (r : ℕ → ℝ≥0) (ℓ : ℝ≥0) :
    Viable (seqGame menu) r ℓ ↔ ∑' k, (r k : ℝ≥0∞) ≤ ℓ := by
  sorry

/-- **Proposition 5.3(4), issuing, schedules that never end.** With the pause on every menu, issuing decisions that
will carry `d_0, d_1, …` passes the round's spend premise and leaves the state viable exactly when
`Σ_k r_k + Σ_k d_k ≤ ℓ`: an effect's whole reach, summed over every later round, is charged when it is admitted. -/
theorem seq_admit_viable_iff (menu : (ℕ → ℝ≥0) → Finset (ℕ → ℝ≥0)) (hpause : ∀ r, (0 : ℕ → ℝ≥0) ∈ menu r)
    (r d : ℕ → ℝ≥0) (ℓ : ℝ≥0) :
    ((seqGame menu).hazard r d ≤ ℓ ∧
      ∀ r' ∈ (seqGame menu).next r d, Viable (seqGame menu) r' (ℓ - (seqGame menu).hazard r d)) ↔
    ∑' k, (r k : ℝ≥0∞) + ∑' k, (d k : ℝ≥0∞) ≤ ℓ := by
  sorry

/-- **Proposition 5.3(4), the controller lost, schedules that never end.** When no new decision can issue (the menu is
the pause alone), `(r, ℓ)` is still viable exactly when `Σ_k r_k ≤ ℓ`. -/
theorem seq_pause_only_viable_iff (r : ℕ → ℝ≥0) (ℓ : ℝ≥0) :
    Viable (seqGame (fun _ => {0})) r ℓ ↔ ∑' k, (r k : ℝ≥0∞) ≤ ℓ := by
  sorry

/-- **An effect with no term whose hazard has no finite sum is never admitted (Section 5, "Irreversibility is charged
at admission").** With the pause on every menu, if the schedule `d` is not summable, issuing it never keeps any ledger
state viable, whatever remains; an effect is admitted only if its hazard over every later round has a finite sum. -/
theorem seq_unsummable_refused (menu : (ℕ → ℝ≥0) → Finset (ℕ → ℝ≥0)) (hpause : ∀ r, (0 : ℕ → ℝ≥0) ∈ menu r)
    (r d : ℕ → ℝ≥0) (ℓ : ℝ≥0) (hd : ¬ Summable d) :
    ¬ ((seqGame menu).hazard r d ≤ ℓ ∧
      ∀ r' ∈ (seqGame menu).next r d, Viable (seqGame menu) r' (ℓ - (seqGame menu).hazard r d)) := by
  sorry

end Schedules

/-! ## I. Proposition 5.4 at the level of the game, with a horizon that may be infinite -/

section Judged

open Veil.Viability Veil.Effects

variable {W A : Type}

/-- **Proposition 5.4(1), on the game.** `V_f = Veil.Effects.planAllowance G af` is the plan's worst case over all
rounds. Along an admitted path `ω` with actions `act`, let each round before `τ` (finite or not) pass against the plan
with margin `g t ≥ 0`: the round's hazard plus `g t` plus the largest `V_f` over the next states its action admits is at
most `V_f` at the round's state; and from `τ` on let the plan choose. Then for every `t ≤ τ`,
`Σ_{i<t} (μ_i + g_i) + V_f(ω_t) ≤ V_f(ω_0)`, and the hazard charged over all time is at most `V_f(ω_0)` less the
margins: `Σ_t μ_t + Σ_{t<τ} g_t ≤ V_f(ω_0)`. -/
theorem step_judged_game (G : LedgerGame W A) (af : W → A) (ω : ℕ → W) (act : ℕ → A) (g : ℕ → ℝ≥0) (τ : ℕ∞)
    (hnext : ∀ t, ω (t + 1) ∈ G.next (ω t) (act t))
    (hpass : ∀ t : ℕ, (t : ℕ∞) < τ → (G.hazard (ω t) (act t) : ℝ≥0∞) + g t +
        (G.next (ω t) (act t)).sup (planAllowance G af) ≤ planAllowance G af (ω t))
    (hplan : ∀ t : ℕ, τ ≤ (t : ℕ∞) → act t = af (ω t)) :
    (∀ t : ℕ, (t : ℕ∞) ≤ τ → (∑ i ∈ Finset.range t, ((G.hazard (ω i) (act i) : ℝ≥0∞) + g i)) +
        planAllowance G af (ω t) ≤ planAllowance G af (ω 0)) ∧
    (∑' t, (G.hazard (ω t) (act t) : ℝ≥0∞)) + ∑' t : ℕ, (if (t : ℕ∞) < τ then (g t : ℝ≥0∞) else 0) ≤
        planAllowance G af (ω 0) := by
  sorry

/-- **Proposition 5.4(1), what remains covers a return to the plan.** Under the premises of `step_judged_game`, with
the plan admitting a next state everywhere and `V_f(ω_0) ≤ L`: at every round `t ≤ τ` the hazard charged so far is
within `L`, and what remains of the allowance, `L − Σ_{i<t} μ_i`, keeps the ledger viable when the plan chooses from
`ω_t` on (`Veil.Effects.plan_viable_iff`). -/
theorem step_judged_viable (G : LedgerGame W A) (af : W → A) (hne : ∀ w, (G.next w (af w)).Nonempty) (L : ℝ≥0)
    (ω : ℕ → W) (act : ℕ → A) (g : ℕ → ℝ≥0) (τ : ℕ∞) (hL : planAllowance G af (ω 0) ≤ L)
    (hnext : ∀ t, ω (t + 1) ∈ G.next (ω t) (act t))
    (hpass : ∀ t : ℕ, (t : ℕ∞) < τ → (G.hazard (ω t) (act t) : ℝ≥0∞) + g t +
        (G.next (ω t) (act t)).sup (planAllowance G af) ≤ planAllowance G af (ω t))
    (hplan : ∀ t : ℕ, τ ≤ (t : ℕ∞) → act t = af (ω t)) :
    ∀ t : ℕ, (t : ℕ∞) ≤ τ → ∑ i ∈ Finset.range t, G.hazard (ω i) (act i) ≤ L ∧
      Viable (planGame G af) (ω t) (L - ∑ i ∈ Finset.range t, G.hazard (ω i) (act i)) := by
  sorry

/-- (definition) The game of Proposition 5.4(3)'s counterexample. States are numbers; at `0` the plan (`false`) stays
at `0` and the other action (`true`) moves to `1`; from `w` with `0 < w < H` either action moves to `w + 1`, and from
`H` back to `0`. A round taken at `H` has hazard `x`; every other round has hazard `0`. -/
def deferGame (H : ℕ) (x : ℝ≥0) : LedgerGame ℕ Bool where
  acts _ := {false, true}
  next w b := if w = 0 then (if b then {1} else {0}) else {if w < H then w + 1 else 0}
  hazard w _ := if w = H ∧ w ≠ 0 then x else 0

/-- **Proposition 5.4(3).** For every horizon `H ≥ 1` and hazard `x > 0` there is a game, a plan and an action that
passes both the round's own comparison (its hazard is at most the plan's in its round) and the comparison over `H`
rounds that values what is left after them at zero (along the path the action and then the plan admit, the hazard in
the first `H` rounds is at most the plan's), and yet fails part 1 of Proposition 5.4: its round's hazard plus the
plan's worst case after it exceeds the plan's worst case where it is taken, so it passes with no margin. -/
theorem judged_needs_reach (H : ℕ) (hH : 1 ≤ H) (x : ℝ≥0) (hx : 0 < x) :
    ∃ (G : LedgerGame ℕ Bool) (af : ℕ → Bool) (w₀ : ℕ) (a : Bool) (q : ℕ → ℕ) (act : ℕ → Bool),
      a ∈ G.acts w₀ ∧ q 0 = w₀ ∧ act 0 = a ∧
      (∀ t, act t ∈ G.acts (q t) ∧ q (t + 1) ∈ G.next (q t) (act t)) ∧ (∀ t, 1 ≤ t → act t = af (q t)) ∧
      PlanPath G af w₀ (fun _ => w₀) ∧
      G.hazard w₀ a ≤ G.hazard w₀ (af w₀) ∧
      ∑ t ∈ Finset.range H, G.hazard (q t) (act t) ≤ ∑ t ∈ Finset.range H, G.hazard w₀ (af w₀) ∧
      planAllowance G af w₀ < (G.hazard w₀ a : ℝ≥0∞) + (G.next w₀ a).sup (planAllowance G af) := by
  sorry

end Judged

/-! ## J. An allowance that holds under every law in a set -/

section Robust

variable {α : Type} [Fintype α]

/-- **An allowance over a set of laws (Section 5, "Expected allowances").** Let `Q h` be a set of laws of the next
outcome at each history. If `c` meets the continuation-allowance condition with the worst expectation over `Q h` in
place of the expectation under one law (`c 0 ≥ 0`, and for every law `q ∈ Q h` and every `n`, the next round's chance
of a harm under `q` plus the allowance for `n` rounds carried to the next history over the outcomes that bring no harm
and keep `G` is within `c (n + 1) h`), then for every process whose law at each history lies in `Q`, from every
reachable history where `G` holds, the chance of a harm within `n` rounds is at most the chance that `G` fails within
them plus `c n h`. -/
theorem robust_allowance (Q : List α → Set (α → ℝ)) (harm : List α → α → Bool) (G : List α → Bool)
    (c : ℕ → List α → ℝ) (hc0 : ∀ h, G h = true → 0 ≤ c 0 h)
    (hc : ∀ h, G h = true → ∀ q ∈ Q h, ∀ n, (∑ x, q x * (if harm h x then 1 else 0)) +
      ∑ x, q x * (if harm h x then 0 else if G (x :: h) then c n (x :: h) else 0) ≤ c (n + 1) h)
    (P : Process α) (hP : ∀ h, P.law h ∈ Q h) :
    ∀ n h, Reach P h → G h = true → harmWithin P harm n h ≤ failWithin P G n h + c n h := by
  sorry

end Robust

/-! ## K. The numbers -/

section Numbers

/-- **The unsupported stratum, worked (Section 5, `examples/stratum_debit.py`).** With a supported risk of `20` per
million, a target of `100` per million and one unsupported stratum of weight `ρ` charged `1`, the debit
`(1 − ρ)·20·10⁻⁶ + ρ` is within the target exactly when `ρ ≤ 4/49999`, which is `80.0016…` per million. -/
theorem worked_stratum_debit :
    (∀ ρ : ℝ, (1 - ρ) * (20 / 10 ^ 6) + ρ * 1 ≤ 100 / 10 ^ 6 ↔ ρ ≤ 4 / 49999) ∧
      (800016 / 10 ^ 10 : ℝ) ≤ 4 / 49999 ∧ (4 / 49999 : ℝ) < 800017 / 10 ^ 10 := by
  sorry

/-- **The call through an unsupported template (Appendix D, round 3).** Its debit, `(1 − w)·k + w` with `k ≥ 0` the
supported per-call bound, is at least its weight `w`. At `w = 1` it exceeds what remains before round 3,
`L_3 = 873/100000`, and is the allotments `a = 9/100000` of `11,111` rounds (`1/a = 11,111.1…`); at `w = 1/1000` it is
at least those of `11.1` rounds; and one such call fits a round's allotment only while `w ≤ 9.0·10⁻⁵`. -/
theorem worked_unsupported_call :
    (873 / 100000 : ℝ) < 1 ∧ (11111 : ℝ) ≤ 1 / (9 / 100000) ∧ 1 / (9 / 100000 : ℝ) < 11112 ∧
      (111 / 10 : ℝ) ≤ (1 / 1000) / (9 / 100000) ∧ (1 / 1000) / (9 / 100000 : ℝ) < 112 / 10 ∧
      ∀ w k : ℝ, 0 ≤ k → w ≤ 1 → w ≤ (1 - w) * k + w * 1 ∧
        ((1 - w) * k + w * 1 ≤ 9 / 100000 → w ≤ 9 / 100000) := by
  sorry

/-- (definition) The worked round's escape chance with `k` authorizers, `s + (1 − s)ρ_A^k`, `s = 1/100`,
`ρ_A = 77/500` (Section 7). -/
def iotaF (k : ℕ) : ℝ := 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ k

/-- (definition) The worked round's common cap at `k = 2` with records: `a/(γ·ῑ(2)·m + U)`, `a = 9·10⁻⁵`,
`γ = 1/1000`, `m = 6`, `U = 90·10⁻⁷ + 10·10⁻⁵` (`examples/spillover.py`). -/
def capF : ℝ := (9 / 100000) / (1 / 1000 * iotaF 2 * 6 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)))

/-- **Section 5's worked step against the plan (`examples/spillover.py`, part F).** A third authorizer on half the
worked round's exposure saves `G = γ·(m·θ*/2)·(ῑ(2) − ῑ(3))`, which is `1.73·10⁻⁵`; it adds `b = n·θ*/2` units of
review work, `14.5`; in Proposition 13.1's flood (slack `Ω − Y₁ = 4`, `Ω = 20`) that lengthens the wait bound by `b/Ω`,
`0.73` rounds, and drains in `b/4`, `3.6` rounds; with up to `66` units waiting a round and a leave chance of `10⁻⁴` per
unit and round, the work left waiting carries `γ·66·(b/4)·10⁻⁴`, `2.4·10⁻⁵`, at `f_out = 1`: more than the round
saves, so the step passes the round's comparison and fails part 1. -/
theorem worked_spillover_reach :
    (1725 / 10 ^ 8 : ℝ) ≤ 1 / 1000 * (6 * capF / 2) * (iotaF 2 - iotaF 3) ∧
      1 / 1000 * (6 * capF / 2) * (iotaF 2 - iotaF 3) < 1735 / 10 ^ 8 ∧
      (1445 / 100 : ℝ) ≤ 100 * capF / 2 ∧ 100 * capF / 2 < 1455 / 100 ∧
      (725 / 1000 : ℝ) ≤ 100 * capF / 2 / 20 ∧ 100 * capF / 2 / 20 < 735 / 1000 ∧
      (355 / 100 : ℝ) ≤ 100 * capF / 2 / 4 ∧ 100 * capF / 2 / 4 < 365 / 100 ∧
      (235 / 10 ^ 7 : ℝ) ≤ 1 / 1000 * (66 * (100 * capF / 2 / 4) * (1 / 10000)) ∧
      1 / 1000 * (66 * (100 * capF / 2 / 4) * (1 / 10000)) < 245 / 10 ^ 7 ∧
      1 / 1000 * (6 * capF / 2) * (iotaF 2 - iotaF 3) < 1 / 1000 * (66 * (100 * capF / 2 / 4) * (1 / 10000)) := by
  sorry

variable {α : Type} [Fintype α]

/-- **Restarting the allowance, worked (Appendix D, round 4).** If every round is covered by a fresh allotment of
`a = 9/100000`, the next round harming with chance exactly `a` at every reachable history, the chance of a harm within
`1,000` rounds is `0.086` to three decimals and within `10,000` rounds `0.59` to two, while the ledger with allowance
`L₀ = 9/1000` admits `100` such rounds in all. -/
theorem worked_restart (P : Process α) (harm : List α → α → Bool)
    (ha : ∀ h, Reach P h → harmNext P harm h = 9 / 100000) :
    (855 / 10000 ≤ harmWithin P harm 1000 [] ∧ harmWithin P harm 1000 [] < 865 / 10000) ∧
      (585 / 1000 ≤ harmWithin P harm 10000 [] ∧ harmWithin P harm 10000 [] < 595 / 1000) ∧
      (9 / 1000 : ℝ) / (9 / 100000) = 100 ∧ ∀ n : ℕ, (n : ℝ) * (9 / 100000) ≤ 9 / 1000 → n ≤ 100 := by
  sorry

/-- **The restart is possible.** There is a process (a coin with chance `9/100000` each round) whose next round harms
with chance exactly `9/100000` at every history, so the figures of `worked_restart` are attained. -/
theorem restart_process_exists :
    ∃ (P : Process Bool) (harm : List Bool → Bool → Bool), ∀ h, harmNext P harm h = 9 / 100000 := by
  sorry

/-- **Proposition 5.6, worked (`examples/assignment_cover.py`).** A hundred equally likely cases; procedure `k ∈ {0, 1}`
fails on case `k` alone, so each fails with chance `1/100`. The assignment that sends case `1` to procedure `1` and
every other case to procedure `0`, each procedure the case on which it fails, fails with chance `2/100`; the assignment
that ignores the observation fails with chance `1/100`; and the sum of the rates, Proposition 5.6(2)'s bound, is
`2/100`. -/
theorem worked_assignment :
    (∀ k : Fin 2, ∑ x : Fin 100, (1 / 100 : ℝ) * (if decide ((x : ℕ) = (k : ℕ)) then 1 else 0) = 1 / 100) ∧
      ∑ x : Fin 100, (1 / 100 : ℝ) *
        (if decide ((x : ℕ) = (((if (x : ℕ) = 1 then 1 else 0 : Fin 2)) : ℕ)) then 1 else 0) = 2 / 100 ∧
      ∑ x : Fin 100, (1 / 100 : ℝ) * (if decide ((x : ℕ) = ((0 : Fin 2) : ℕ)) then 1 else 0) = 1 / 100 ∧
      ∑ k : Fin 2, ∑ x : Fin 100, (1 / 100 : ℝ) * (if decide ((x : ℕ) = (k : ℕ)) then 1 else 0) = 2 / 100 := by
  sorry

/-- **Spells of blind rounds, the spell law (Section 2, `examples/spells.py`).** Forty rounds; under the law that makes
all forty blind together with chance `1/20` and none blind otherwise, each round is blind with chance `1/20` (the share),
and the chance of at least `h` escapes, an attempt in every round that only a blind round lets through, is `1/20` for
every `h` from `1` to `40`. -/
theorem worked_spell_law :
    (∀ i : Fin 40, ∑ ω : Fin 40 → Bool,
      (if ω = (fun _ => true) then (1 / 20 : ℝ) else if ω = (fun _ => false) then 19 / 20 else 0) *
        (if ω i then 1 else 0) = 1 / 20) ∧
    (∀ h : ℕ, 1 ≤ h → h ≤ 40 → ∑ ω : Fin 40 → Bool,
      (if ω = (fun _ => true) then (1 / 20 : ℝ) else if ω = (fun _ => false) then 19 / 20 else 0) *
        (if h ≤ (Finset.univ.filter fun i => ω i = true).card then 1 else 0) = 1 / 20) := by
  sorry

end Numbers

end

end Veil.LedgerForever
