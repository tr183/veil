/-
veil: release 57, the ledger on any probability space (Theorem 5.1, Proposition 11.15(c) and (d)), and tests that all
come back clean. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/LedgerSpace.lean` repeats every statement word for word. Helper lemmas
carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. -/
import Mathlib
import Veil.BlindRace

/-!
# Veil.LedgerSpace: the ledger with no finite set of outcomes

Theorem 5.1 on any probability space, from the start and from every later history, within a horizon and for all time.
The history before round `t` (rounds are counted from 0) is a σ-algebra `F t`, so it may hold scores and other
real-valued measurements, and what an adversary knows.

Letters: `S (t + 1)` is the event of a severe harm in round `t`; `G t`, known to `F t`, is the event that the
certificates have held up to round `t`, so that `G (t + 1) ⊆ G t`; `a t ≥ 0` is the allotment of round `t`, a quantity
of the history; `allowance L₀ a t = L₀ − a 0 − … − a (t − 1)` is what is left at its opening, the paper's `L(h)`.

The premises are those of the paper, each asked only where the certificates hold:
- cover: the chance of a severe harm in round `t`, given `F t`, is at most `a t`;
- spend: `a t ≤ allowance L₀ a t`, which is the same as `a 0 + … + a t ≤ L₀` (`spend_iff`).
Nothing is asked of the allotments beyond this: that they are bounded, so that they have means, is derived.

1. Theorem 5.1: `ledger_space` (by round `T`), `ledger_space_ever` (for all time), `ledger_space_from` and
   `ledger_space_from_ever` (given the history at any later round at which the certificates hold, with the allowance
   left there), `ledger_space_total` and `ledger_space_total_ever` (the failures of the certificates charged round by
   round). `joint_ledger_ever`: Corollary 5.2's second form for all time, for observations of any kind.
2. Proposition 11.15(c): `class_ledger` and `class_ledger_ever`, a ledger of its own for serious injury. Proposition
   11.15(d): `injuries_ledger` and `injuries_ledger_ever`, the expected number of serious injuries, with no premise that
   a round's number has a finite mean.
3. Tests one by one: `clean_le` and `clean_eq`, the chance that `N` tests all come back clean; `clean_bound_covers`, the
   one-sided bound `1 − α ^ (1 / N)` read from a clean record; `no_smaller_endpoint` and `clean_rule_ge`, no smaller
   endpoint covers (the tests of Proposition 8.13, Proposition 8.3(a), and the ledger paper's "Why evidence at a fixed
   rate falls short").
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace Veil.LedgerSpace

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### Conditional chances in `[0, ∞]` -/

/-- (helper) The conditional chance of an event, as a real number and in `[0, ∞]`. -/
theorem cond_ennreal {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (E : Set Ω)
    (hE : MeasurableSet E) : μ⁻[E.indicator 1|m] =ᵐ[μ] fun ω => ENNReal.ofReal ((μ⟦E|m⟧) ω) := by
  sorry

/-- (helper) The tower rule in `[0, ∞]`. -/
theorem cond_tower {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m')
    (hm' : m' ≤ mΩ) (f : Ω → ℝ≥0∞) : μ⁻[μ⁻[f|m']|m] =ᵐ[μ] μ⁻[f|m] := by
  sorry

/-- (helper) An event of the past passes through the conditional expectation in `[0, ∞]`. -/
theorem cond_on_event {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (J : Set Ω) (hJ : MeasurableSet[m] J) (f : Ω → ℝ≥0∞) : μ⁻[J.indicator f|m] =ᵐ[μ] J.indicator μ⁻[f|m] := by
  sorry

/-! ### 1. The ledger (Theorem 5.1) -/

/-- (definition) The allowance left at the opening of round `t`: `L₀` at the start, less the allotments of the rounds
before `t`. So `L (t + 1) = L t − a t` on every path, as in Section 5 (`allowance_succ`). -/
def allowance (L₀ : ℝ) (a : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ := L₀ - ∑ i ∈ range t, a i ω

omit mΩ in
/-- (helper) Each round's allotment is debited and never returned. -/
theorem allowance_succ (L₀ : ℝ) (a : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    allowance L₀ a (t + 1) ω = allowance L₀ a t ω - a t ω := by
  sorry

omit mΩ in
/-- (helper) Spend, in the two ways of saying it: the allotment is at most what is left, or the allotments so far, this
one included, add up to at most `L₀`. -/
theorem spend_iff (L₀ : ℝ) (a : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    a t ω ≤ allowance L₀ a t ω ↔ ∑ i ∈ range (t + 1), a i ω ≤ L₀ := by
  sorry

omit mΩ in
/-- (helper) On every path the allotments from round `s` on, counted while the certificates hold, add up to at most the
allowance left at round `s`, and to nothing if the certificates have failed by then. -/
theorem spent_le_left (G : ℕ → Set Ω) (hanti : Antitone G) (a : ℕ → Ω → ℝ) (L₀ : ℝ) (ω : Ω) (ha0 : ∀ t, 0 ≤ a t ω)
    (hspend : ∀ t, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) (s : ℕ) :
    ∑' i, (G (s + i)).indicator (fun ω => ENNReal.ofReal (a (s + i) ω)) ω ≤
      (G s).indicator (fun ω => ENNReal.ofReal (allowance L₀ a s ω)) ω := by
  sorry

/-- (helper) The ledger given the history at round `s`, in `[0, ∞]`: `N` is an event that holds wherever a round
counted opens with the certificates failed. -/
theorem ledger_core [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω) (hS : ∀ t, MeasurableSet (S t))
    (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (a : ℕ → Ω → ℝ) (ha : ∀ t, Measurable[F t] (a t))
    (ha0 : ∀ t ω, 0 ≤ a t ω) (L₀ : ℝ) (hcover : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦S (t + 1)|F t⟧) ω ≤ a t ω)
    (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) (s : ℕ) (H N : Set Ω) (hN : MeasurableSet N)
    (hH : ∀ ω ∈ H, ω ∈ N ∨ ∃ i, ω ∈ S (s + i + 1) ∩ G (s + i)) :
    μ⁻[H.indicator 1|F s] ≤ᵐ[μ] fun ω => μ⁻[N.indicator 1|F s] ω +
      (G s).indicator (fun ω => ENNReal.ofReal (allowance L₀ a s ω)) ω := by
  sorry

/-- (helper) From the history at the start to the start. -/
theorem ledger_start [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H N J : Set Ω) (hH : MeasurableSet H)
    (hN : MeasurableSet N) (a : ℕ → Ω → ℝ) (L₀ : ℝ) (h : μ⁻[H.indicator 1|F 0] ≤ᵐ[μ] fun ω =>
      μ⁻[N.indicator 1|F 0] ω + J.indicator (fun ω => ENNReal.ofReal (allowance L₀ a 0 ω)) ω) :
    μ H ≤ μ N + ENNReal.ofReal L₀ := by
  sorry

/-- **Theorem 5.1, the ledger, on any probability space.** `F t` is the history before round `t`, `S (t + 1)` the event
of a severe harm in round `t`, and `G t`, known to `F t`, the event that the certificates have held up to round `t`
(nested). The allotments `a t ≥ 0` are quantities of the history. Premises, for the rounds before `T` and only where the
certificates hold: cover, the chance of a severe harm in round `t` given the history is at most `a t`; and spend, `a t`
is at most the allowance left. Then the chance of a severe harm by `T` is at most the chance that the certificates fail
by `T`, plus `L₀`. -/
theorem ledger_space [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω) (hS : ∀ t, MeasurableSet (S t))
    (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (a : ℕ → Ω → ℝ) (ha : ∀ t, Measurable[F t] (a t))
    (ha0 : ∀ t ω, 0 ≤ a t ω) (L₀ : ℝ) (T : ℕ)
    (hcover : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦S (t + 1)|F t⟧) ω ≤ a t ω)
    (hspend : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) :
    μ (⋃ t ∈ range T, S (t + 1)) ≤ μ (G T)ᶜ + ENNReal.ofReal L₀ := by
  sorry

/-- **Theorem 5.1 for all time, on any probability space.** If cover and spend hold in every round that opens with the
certificates holding, the chance that a severe harm ever comes is at most the chance that the certificates ever fail,
plus `L₀`. -/
theorem ledger_space_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω)
    (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (a : ℕ → Ω → ℝ)
    (ha : ∀ t, Measurable[F t] (a t)) (ha0 : ∀ t ω, 0 ≤ a t ω) (L₀ : ℝ)
    (hcover : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦S (t + 1)|F t⟧) ω ≤ a t ω)
    (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) :
    μ (⋃ t, S (t + 1)) ≤ μ (⋃ t, (G t)ᶜ) + ENNReal.ofReal L₀ := by
  sorry

/-- (helper) From `[0, ∞]` back to real chances, where the certificates hold at round `s`. -/
theorem ledger_real [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω) (a : ℕ → Ω → ℝ)
    (ha0 : ∀ t ω, 0 ≤ a t ω) (L₀ : ℝ) (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) (s : ℕ)
    (H N : Set Ω) (hH : MeasurableSet H) (hN : MeasurableSet N) (h : μ⁻[H.indicator 1|F s] ≤ᵐ[μ] fun ω =>
      μ⁻[N.indicator 1|F s] ω + (G s).indicator (fun ω => ENNReal.ofReal (allowance L₀ a s ω)) ω) :
    ∀ᵐ ω ∂μ, ω ∈ G s → (μ⟦H|F s⟧) ω ≤ (μ⟦N|F s⟧) ω + allowance L₀ a s ω := by
  sorry

/-- **Theorem 5.1 from any later history, on any probability space.** Given the history before round `s`, wherever the
certificates hold there, the chance of a severe harm within the next `n` rounds is at most the chance that the
certificates fail within them, plus the allowance left at that history. -/
theorem ledger_space_from [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω)
    (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (a : ℕ → Ω → ℝ)
    (ha : ∀ t, Measurable[F t] (a t)) (ha0 : ∀ t ω, 0 ≤ a t ω) (L₀ : ℝ)
    (hcover : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦S (t + 1)|F t⟧) ω ≤ a t ω)
    (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) (s n : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ G s →
      (μ⟦⋃ i ∈ range n, S (s + i + 1)|F s⟧) ω ≤ (μ⟦(G (s + n))ᶜ|F s⟧) ω + allowance L₀ a s ω := by
  sorry

/-- **Theorem 5.1 from any later history, for all time.** Given the history before round `s`, wherever the certificates
hold there, the chance that a severe harm ever comes from then on is at most the chance that the certificates ever fail,
plus the allowance left at that history. -/
theorem ledger_space_from_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω)
    (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (a : ℕ → Ω → ℝ)
    (ha : ∀ t, Measurable[F t] (a t)) (ha0 : ∀ t ω, 0 ≤ a t ω) (L₀ : ℝ)
    (hcover : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦S (t + 1)|F t⟧) ω ≤ a t ω)
    (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) (s : ℕ) :
    ∀ᵐ ω ∂μ, ω ∈ G s →
      (μ⟦⋃ i, S (s + i + 1)|F s⟧) ω ≤ (μ⟦⋃ t, (G t)ᶜ|F s⟧) ω + allowance L₀ a s ω := by
  sorry

/-- (helper) An event whose conditional chance is at most `c` on an event `J` of the past meets `J` with chance at most
`c` times that of `J`. -/
theorem inter_le_of_bound {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J) (c : ℝ)
    (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ c) : μ (E ∩ J) ≤ ENNReal.ofReal c * μ J := by
  sorry

/-- (helper) Certificates that hold at the start and fail in round `t` with chance at most `δ t`, given the history,
have failed by round `T` with chance at most `δ 0 + … + δ (T − 1)`. -/
theorem fail_le_sum [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet[F t] (G t))
    (hstart : ∀ᵐ ω ∂μ, ω ∈ G 0) (δ : ℕ → ℝ) (T : ℕ)
    (hfail : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦(G (t + 1))ᶜ|F t⟧) ω ≤ δ t) :
    μ (G T)ᶜ ≤ ∑ t ∈ range T, ENNReal.ofReal (δ t) := by
  sorry

/-- **Theorem 5.1, the failures charged round by round, on any probability space.** If the certificates hold at the
start and fail in round `t` with chance at most `δ t ≥ 0` given the history, wherever they still hold, then under cover
and spend the chance of a severe harm by `T` is at most `δ 0 + … + δ (T − 1) + L₀`. -/
theorem ledger_space_total [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω)
    (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (a : ℕ → Ω → ℝ)
    (ha : ∀ t, Measurable[F t] (a t)) (ha0 : ∀ t ω, 0 ≤ a t ω) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (T : ℕ)
    (hcover : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦S (t + 1)|F t⟧) ω ≤ a t ω)
    (hspend : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) (hstart : ∀ᵐ ω ∂μ, ω ∈ G 0) (δ : ℕ → ℝ)
    (hδ : ∀ t, 0 ≤ δ t) (hfail : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦(G (t + 1))ᶜ|F t⟧) ω ≤ δ t) :
    μ (⋃ t ∈ range T, S (t + 1)) ≤ ENNReal.ofReal (∑ t ∈ range T, δ t + L₀) := by
  sorry

/-- **Theorem 5.1, the failures charged round by round, for all time.** For all time the `δ t` must have a finite sum.
-/
theorem ledger_space_total_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω)
    (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (a : ℕ → Ω → ℝ)
    (ha : ∀ t, Measurable[F t] (a t)) (ha0 : ∀ t ω, 0 ≤ a t ω) (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (hcover : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦S (t + 1)|F t⟧) ω ≤ a t ω)
    (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) (hstart : ∀ᵐ ω ∂μ, ω ∈ G 0) (δ : ℕ → ℝ)
    (hδ : ∀ t, 0 ≤ δ t) (hsum : Summable δ) (hfail : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦(G (t + 1))ᶜ|F t⟧) ω ≤ δ t) :
    μ (⋃ t, S (t + 1)) ≤ ENNReal.ofReal (∑' t, δ t + L₀) := by
  sorry

/-- **Corollary 5.2, second form, for all time and for observations of any kind.** `O t` is what the bottleneck has
observed before round `t`: any sub-σ-algebra, which need not show whether the certificates hold. If the chance of a
severe harm in round `t` while the certificates hold, given `O t`, is at most the allotment `a t ≥ 0`, a quantity of
what was observed, and the allotments add up to at most `L₀` on every path, then the chance that a severe harm ever
comes is at most the chance that the certificates ever fail plus the expected spend, and that is at most `L₀`. -/
theorem joint_ledger_ever [IsProbabilityMeasure μ] (O : ℕ → MeasurableSpace Ω) (hO : ∀ t, O t ≤ mΩ) (S G : ℕ → Set Ω)
    (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet (G t)) (a : ℕ → Ω → ℝ)
    (ha : ∀ t, Measurable[O t] (a t)) (ha0 : ∀ t ω, 0 ≤ a t ω) (L₀ : ℝ)
    (hcover : ∀ t, ∀ᵐ ω ∂μ, (μ⟦S (t + 1) ∩ G t|O t⟧) ω ≤ a t ω)
    (hspend : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, a t ω ≤ L₀) :
    μ (⋃ t, S (t + 1)) ≤ μ (⋃ t, (G t)ᶜ) + ∫⁻ ω, ∑' t, ENNReal.ofReal (a t ω) ∂μ ∧
      ∫⁻ ω, ∑' t, ENNReal.ofReal (a t ω) ∂μ ≤ ENNReal.ofReal L₀ := by
  sorry

/-! ### 2. Harms with a ledger of their own (Proposition 11.15(c) and (d)) -/

/-- **A ledger of its own (Proposition 11.15(c)).** `I t` is the event of a serious injury through the bottleneck in
round `t`. If, at each history at which the certificates hold, the class's allotment `a t ≥ 0` bounds the chance of a
serious injury in that round, and the allotments through `T` come from an allowance `ε₂` that is never refilled, the
chance of a serious injury by `T` is at most `ε₂` plus the chance that the certificates fail by `T`. -/
theorem class_ledger [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (I G : ℕ → Set Ω) (hI : ∀ t, MeasurableSet (I t))
    (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (a : ℕ → Ω → ℝ) (ha : ∀ t, Measurable[F t] (a t))
    (ha0 : ∀ t ω, 0 ≤ a t ω) (ε₂ : ℝ) (T : ℕ) (hcover : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦I t|F t⟧) ω ≤ a t ω)
    (hspend : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance ε₂ a t ω) :
    μ (⋃ t ∈ range T, I t) ≤ ENNReal.ofReal ε₂ + μ (G T)ᶜ := by
  sorry

/-- **A ledger of its own, for all time (Proposition 11.15(c), `T` unbounded).** One allowance `ε₂` for all time bounds
the chance that a serious injury through the bottleneck ever comes, with the chance that the certificates ever fail. -/
theorem class_ledger_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (I G : ℕ → Set Ω)
    (hI : ∀ t, MeasurableSet (I t)) (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (a : ℕ → Ω → ℝ)
    (ha : ∀ t, Measurable[F t] (a t)) (ha0 : ∀ t ω, 0 ≤ a t ω) (ε₂ : ℝ)
    (hcover : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦I t|F t⟧) ω ≤ a t ω)
    (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance ε₂ a t ω) :
    μ (⋃ t, I t) ≤ ENNReal.ofReal ε₂ + μ (⋃ t, (G t)ᶜ) := by
  sorry

/-- **Frequent injuries, for all time (Proposition 11.15(d), `T` unbounded).** As `injuries_ledger`, over all rounds. -/
theorem injuries_ledger_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (N : ℕ → Ω → ℝ≥0∞) (hN : ∀ t, Measurable (N t))
    (a : ℕ → Ω → ℝ) (ha0 : ∀ t ω, 0 ≤ a t ω) (ε₂ : ℝ)
    (hround : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⁻[N t|F t]) ω ≤ ENNReal.ofReal (a t ω))
    (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance ε₂ a t ω) :
    ∫⁻ ω, ∑' t, (G t).indicator (N t) ω ∂μ ≤ ENNReal.ofReal ε₂ := by
  sorry

/-- **Frequent injuries (Proposition 11.15(d)).** `N t` is the number of serious injuries through the bottleneck in
round `t`. If, at each history at which the certificates hold, the allotment `a t ≥ 0` bounds the expected number in
that round, and the allotments through `T` come from an allowance `ε₂`, which may exceed one, the expected number by
`T`, counted in the rounds that open with the certificates holding, is at most `ε₂`. The expected numbers are taken in
`[0, ∞]`, so nothing is asked of the rounds that open after a failure, whose numbers may have no finite mean: this drops
the premise that `Veil.GrowingLevel.expected_ledger` adds. -/
theorem injuries_ledger [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (N : ℕ → Ω → ℝ≥0∞) (hN : ∀ t, Measurable (N t))
    (a : ℕ → Ω → ℝ) (ha0 : ∀ t ω, 0 ≤ a t ω) (ε₂ : ℝ) (T : ℕ)
    (hround : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⁻[N t|F t]) ω ≤ ENNReal.ofReal (a t ω))
    (hspend : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance ε₂ a t ω) :
    ∫⁻ ω, ∑ t ∈ range T, (G t).indicator (N t) ω ∂μ ≤ ENNReal.ofReal ε₂ := by
  sorry

/-! ### 3. Tests one by one that all come back clean -/

/-- (helper) An event whose conditional chance is `c` on an event `J` of the past meets `J` with chance `c` times that
of `J`. -/
theorem inter_eq_of_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J) (c : ℝ)
    (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω = c) : μ (E ∩ J) = ENNReal.ofReal c * μ J := by
  sorry

omit mΩ in
/-- (helper) One more clean test. -/
theorem clean_succ (A : ℕ → Set Ω) (n : ℕ) :
    {ω | ∀ i < n + 1, ω ∉ A i} = (A n)ᶜ ∩ {ω | ∀ i < n, ω ∉ A i} := by
  sorry

/-- **Tests one by one, all clean: at most.** `A i` is the event that test `i` fails (finds the checks blind), and `F i`
what is known before it. If each of `N` tests, given what is known before it and no failure so far, fails with chance at
least `s`, then all `N` come back clean with chance at most `(1 − s) ^ N`. The tests need not be independent: what an
adversary or the tester does between them may depend on all that `F` holds. -/
theorem clean_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (s : ℝ) (hs1 : s ≤ 1) (N : ℕ)
    (h : ∀ i < N, ∀ᵐ ω ∂μ, (∀ k < i, ω ∉ A k) → s ≤ (μ⟦A i|F i⟧) ω) :
    μ {ω | ∀ i < N, ω ∉ A i} ≤ ENNReal.ofReal ((1 - s) ^ N) := by
  sorry

/-- **Tests one by one, all clean: exactly.** If each of `N` tests, given what is known before it and no failure so far,
fails with chance exactly `s`, all `N` come back clean with chance exactly `(1 − s) ^ N`. -/
theorem clean_eq [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (s : ℝ) (hs1 : s ≤ 1) (N : ℕ)
    (h : ∀ i < N, ∀ᵐ ω ∂μ, (∀ k < i, ω ∉ A k) → (μ⟦A i|F i⟧) ω = s) :
    μ {ω | ∀ i < N, ω ∉ A i} = ENNReal.ofReal ((1 - s) ^ N) := by
  sorry

/-- (helper) `(1 − s) ^ N ≤ α` exactly when `s` is at least `1 − α ^ (1 / N)`. -/
theorem clean_pow_le_iff (α s : ℝ) (hα : 0 < α) (hs1 : s ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    (1 - s) ^ N ≤ α ↔ 1 - α ^ (1 / (N : ℝ)) ≤ s := by
  sorry

/-- **The bound read from a clean record covers.** Let each of `N ≥ 1` tests taken one by one, given what is known
before it and no failure so far, fail with chance at least `s`. A rule that reads the one-sided bound `1 − α ^ (1 / N)`
from a clean record, and claims nothing from any other, is right about `s` with chance at least `1 − α`. -/
theorem clean_bound_covers [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (s : ℝ) (hs1 : s ≤ 1) (N : ℕ) (hN : 1 ≤ N) (α : ℝ) (hα : 0 < α)
    (h : ∀ i < N, ∀ᵐ ω ∂μ, (∀ k < i, ω ∉ A k) → s ≤ (μ⟦A i|F i⟧) ω) :
    ENNReal.ofReal (1 - α) ≤ μ {ω | (∀ i < N, ω ∉ A i) → s ≤ 1 - α ^ (1 / (N : ℝ))} := by
  sorry

/-- (definition) Tests that fail independently, each with chance `s`: the outcomes are coins, `true` for a failure. -/
noncomputable def coins (s : unitInterval) : Measure (ℕ → Bool) := Measure.infinitePi fun _ => BlindRace.coin s

instance coins_prob (s : unitInterval) : IsProbabilityMeasure (coins s) := by
  unfold coins; infer_instance

/-- (helper) A test's result is known before the next. -/
theorem coins_known (i : ℕ) : MeasurableSet[BlindRace.past Bool (i + 1)] {ω : ℕ → Bool | ω i = true} := by
  sorry

/-- (helper) The premise of `clean_eq` can be met at every `s`: given all earlier results, each test fails with chance
exactly `s`. -/
theorem coins_exact (s : unitInterval) (i : ℕ) :
    (coins s)⟦{ω | ω i = true}|BlindRace.past Bool i⟧ =ᵐ[coins s] fun _ => (s : ℝ) := by
  sorry

/-- (helper) The chance that `N` such tests all come back clean. -/
theorem coins_clean (s : unitInterval) (N : ℕ) :
    coins s {ω | ∀ i < N, ω i = false} = ENNReal.ofReal ((1 - s) ^ N) := by
  sorry

/-- **No smaller deterministic endpoint covers.** For every `b` below `1 − α ^ (1 / N)` there is a chance `s > b` such
that `N` tests, each failing with chance exactly `s` given all before it, all come back clean with chance above `α`: a
rule that reads `b` from a clean record is then wrong about `s` with chance above `α`. -/
theorem no_smaller_endpoint (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (N : ℕ) (hN : 1 ≤ N) (b : ℝ)
    (hb : b < 1 - α ^ (1 / (N : ℝ))) :
    ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ b < s ∧
      ENNReal.ofReal α < coins s {ω | ∀ i < N, ω i = false} := by
  sorry

/-- **Every rule with this confidence reads at least `1 − α ^ (1 / N)` from a clean record.** Let `U` give a bound for
every record of `N` tests (`true` for a failure). If, whatever the chance `s` in `(0, 1)` with which each test fails,
`U` lies below `s` with chance at most `α`, its value on the clean record is at least `1 − α ^ (1 / N)`. -/
theorem clean_rule_ge (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (N : ℕ) (hN : 1 ≤ N) (U : (Fin N → Bool) → ℝ)
    (h : ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 → coins s {ω | U (fun i => ω i) < s} ≤ ENNReal.ofReal α) :
    1 - α ^ (1 / (N : ℝ)) ≤ U fun _ => false := by
  sorry

end Veil.LedgerSpace
