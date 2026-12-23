/-
veil: release 55, how long a gate can last: the failures a harm needs, when its chance is bounded, and when it is
certain (Proposition 11.24). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/JoinedLaw.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.JoinedLaw: how long a gate can last

Proposition 11.24 of version 5, its lemma, and what the text says of drills. Rounds are numbered from `0`; round `t`
leads from the level `X t` to `X (t + 1)`, and `ℱ t` is what is known before it. `wSum q k`, the paper's `W_k`, is written
`w(k)` in the docstrings.

1. The lemma in the proof of 11.24. `harm_needs_episode`: the harm needs `N` failures in one episode, for any clear time
   `G`. `ClearTime` covers no recovery and the boundary with `G = ⊤` (`Needs.clear_top`); a finite `G` exists strictly
   inside (`clear_exists`), and on the boundary for `N − 1` failures (`boundary_clear`) and never for `N`
   (`boundary_no_clear_time`). `run_brings_harm`: `N` failed rounds in a row bring the harm.
   Proposition 11.24(a): `passive_never`, `needs_iff`: with `b ≤ ϱ x` the level never crosses, whatever rounds the gate
   is down, and otherwise `N` exists.
2. Proposition 11.24(c). `gate_bound`, `kinds_bound`: the chance of harm ever is at most `∑ p t * R t ^ (N − 1)`, and the
   same summed over kinds of episode, from conditional chances on a filtration. `kinds_apart_fail`: a kind must belong
   to a whole episode.
3. Proposition 11.24(b). `harm_certain`: with chances that never rise and an infinite sum, harm is certain.
   `steady_gate_harm_certain`: when nothing improves, for every headroom.
4. Why "never rise" is needed. `never_rise_needed`: an infinite sum and no harm. `zero_sum_certain_harm`: a sum of
   zero and certain harm. `gate_exact`: a gate exists for every pair of schedules. `even_rounds_can_harm`: with a
   clear time longer than one round, failures in even rounds only are not harmless.
5. The exact law for any dependence, which the paper does not print. `no_harm_exact`, `harm_certain_iff`: the exact
   chance of no harm, for rounds with outcomes in any measurable spaces.
6. Drills (the text after 11.24). `no_bound_from_record`, `drills_certify_no_bound`: drills certify no bound on how long
   real failures last, without a premise.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.JoinedLaw

/-! ### 1. The stock, the failures it needs, and the clear time -/

/-- `1 + q + ⋯ + q ^ (k − 1)`, the paper's `W_k`: what `k` failed rounds in a row leave behind, in units of one
failure's extra. -/
def wSum (q : ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, q ^ i

/-- **The stock.** `X t` is the level after `t` rounds, and `D` is the set of rounds in which the gate is down. It
starts at or below `x₀`, is never negative, recovers in each round by some share `s` between `ϱ` and `1`, and takes in
at most `ϱ x₀` in a round with the gate up and at most `b` in a round with the gate down. Round `t` leads from `X t` to
`X (t + 1)`. -/
structure Stock (ϱ x₀ b : ℝ) (D : Set ℕ) (X : ℕ → ℝ) : Prop where
  start : X 0 ≤ x₀
  nonneg : ∀ t, 0 ≤ X t
  step : ∀ t, ∃ s y, ϱ ≤ s ∧ s ≤ 1 ∧ X (t + 1) = (1 - s) * X t + y ∧ (t ∈ D → y ≤ b) ∧ (t ∉ D → y ≤ ϱ * x₀)

/-- **The stock at its worst.** It starts at `x₀` or above, recovers by no more than `ϱ` a round, and takes in at least
`b` in a failed round and at least `ϱ x₀` in any other. The case in the text, with equality throughout, is one. -/
structure Worst (ϱ x₀ b : ℝ) (D : Set ℕ) (X : ℕ → ℝ) : Prop where
  start : x₀ ≤ X 0
  down : ∀ t ∈ D, (1 - ϱ) * X t + b ≤ X (t + 1)
  up : ∀ t ∉ D, (1 - ϱ) * X t + ϱ * x₀ ≤ X (t + 1)

/-- **`N`, the failures that the harm needs**: the least `k` with `β w(k) > M`, where `β = b − ϱ x₀` is the extra that
enters while the gate is down and `M = x − x₀` is the headroom below the threshold `x`. -/
def Needs (ϱ x₀ b x : ℝ) (N : ℕ) : Prop := IsLeast {k | x - x₀ < (b - ϱ * x₀) * wSum (1 - ϱ) k} N

/-- Round `j` comes after round `s`, by at most `G` rounds. `G = ⊤` sets no limit. -/
def Near (G : ℕ∞) (s j : ℕ) : Prop := s < j ∧ ((j - s : ℕ) : ℕ∞) ≤ G

/-- **`G` is a clear time for `n` failures.** Either `G = ⊤` and `β w(n − 1) ≤ M`, or recovery is positive and
`G = K − n + 1` for some window `K ≥ n` with `β (w(n − 1) + (1 − ϱ) ^ K / ϱ) ≤ M`. The text takes the least such `K`. -/
def ClearTime (ϱ x₀ b x : ℝ) (n : ℕ) (G : ℕ∞) : Prop :=
  (G = ⊤ ∧ (b - ϱ * x₀) * wSum (1 - ϱ) (n - 1) ≤ x - x₀) ∨
  (0 < ϱ ∧ ∃ K : ℕ, n ≤ K ∧ G = ((K - n + 1 : ℕ) : ℕ∞) ∧
    (b - ϱ * x₀) * (wSum (1 - ϱ) (n - 1) + (1 - ϱ) ^ K / ϱ) ≤ x - x₀)

/-- After the failure in round `s` there are at least `n` more, each at most `G` rounds after the one before it. -/
def More (D : Set ℕ) (G : ℕ∞) : ℕ → ℕ → Prop
  | 0, _ => True
  | n + 1, s => ∃ j, Near G s j ∧ j ∈ D ∧ More D G n j

/-- An episode begins in round `t`: the gate is down in round `t`, and no failure came within `G` rounds before it. -/
def Begins (D : Set ℕ) (G : ℕ∞) (t : ℕ) : Prop := t ∈ D ∧ ∀ s ∈ D, ¬ Near G s t

/-- Some episode has at least `N` failures. -/
def Episode (D : Set ℕ) (G : ℕ∞) (N : ℕ) : Prop := ∃ t, Begins D G t ∧ More D G (N - 1) t

/-- (helper) One more term of the sum. -/
theorem w_succ (q : ℝ) (k : ℕ) : wSum q (k + 1) = wSum q k + q ^ k := by
  sorry

/-- (helper) The empty sum. -/
theorem w_zero (q : ℝ) : wSum q 0 = 0 := by
  sorry

/-- (helper) With no recovery, `wSum` counts the failures. -/
theorem w_one (k : ℕ) : wSum 1 k = k := by
  sorry

/-- (helper) The recursion from the first round. -/
theorem w_succ' (q : ℝ) (k : ℕ) : wSum q (k + 1) = q * wSum q k + 1 := by
  sorry

/-- (helper) The sum grows with the number of terms. -/
theorem w_mono {q : ℝ} (hq : 0 ≤ q) : Monotone (wSum q) := by
  sorry

/-- (helper) `ϱ w(k) = 1 − (1 − ϱ) ^ k`. -/
theorem rho_mul_w (ϱ : ℝ) (k : ℕ) : ϱ * wSum (1 - ϱ) k = 1 - (1 - ϱ) ^ k := by
  sorry

/-- (helper) Different powers sum to at most the first ones. -/
theorem sum_pow_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (A : Finset ℕ) : ∑ a ∈ A, q ^ a ≤ wSum q A.card := by
  sorry

/-- (helper) The ages, counted back from round `t`, of the failures in the rounds before `t`. -/
noncomputable def ages (D : Set ℕ) (t : ℕ) : Finset ℕ :=
  open Classical in (range t).filter fun k => t - 1 - k ∈ D

/-- (helper) The ages of the failures before round `t`. -/
theorem mem_ages {D : Set ℕ} {t k : ℕ} : k ∈ ages D t ↔ k < t ∧ t - 1 - k ∈ D := by
  sorry

/-- (helper) **The trace of past failures.** The level after `t` rounds is at most `x₀` plus the extra of each past
failure, reduced by recovery since. -/
theorem le_trace {ϱ x₀ b : ℝ} {D : Set ℕ} {X : ℕ → ℝ} (hX : Stock ϱ x₀ b D X) (t : ℕ) :
    X t ≤ x₀ + (b - ϱ * x₀) * ∑ k ∈ ages D t, (1 - ϱ) ^ k := by
  sorry

/-- (helper) A longer clear time keeps what is near. -/
theorem near_mono {G G' : ℕ∞} (h : G ≤ G') {s j : ℕ} (hs : Near G s j) : Near G' s j := by
  sorry

/-- (helper) A longer clear time keeps an episode together. -/
theorem more_mono {D : Set ℕ} {G G' : ℕ∞} (h : G ≤ G') : ∀ {n s : ℕ}, More D G n s → More D G' n s := by
  sorry

/-- (helper) At least `n + 1` more is at least `n` more. -/
theorem more_pred {D : Set ℕ} {G : ℕ∞} : ∀ {n s : ℕ}, More D G (n + 1) s → More D G n s := by
  sorry

/-- (helper) Every failure belongs to an episode, and that episode has at least as many failures as follow it. -/
theorem begins_of_more {D : Set ℕ} {G : ℕ∞} {n : ℕ} (s : ℕ) (hs : s ∈ D) (hm : More D G n s) :
    ∃ t, Begins D G t ∧ More D G n t := by
  sorry

/-- (helper) `n + 1` failures in a window of `g + n` rounds: each comes at most `g` rounds after the one before. -/
theorem more_of_window {D : Set ℕ} (g : ℕ) : ∀ (n a : ℕ) (S : Finset ℕ), (∀ s ∈ S, s ∈ D) → S.card = n + 1 →
    (∀ s ∈ S, a ≤ s ∧ s + 1 ≤ a + g + n) → ∃ s ∈ S, (∀ j ∈ S, s ≤ j) ∧ More D (g : ℕ∞) n s := by
  sorry

/-- **The harm needs at least `N` failures in one episode (the lemma in the proof of Proposition 11.24(c)).** Whenever
the level is above the threshold, some episode has at least `N` failures, where `G` is any clear time for `N`. This
covers `ϱ = 0` (with `G = ⊤`) and the boundary `β w(N − 1) = M` (with `G = ⊤`, or with one failure fewer and `G`
finite). -/
theorem harm_needs_episode {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ} (hN : 1 ≤ N) {G : ℕ∞}
    (hG : ClearTime ϱ x₀ b x N G) {D : Set ℕ} {X : ℕ → ℝ} (hX : Stock ϱ x₀ b D X) {t : ℕ} (ht : x < X t) :
    Episode D G N := by
  sorry

/-- (helper) The level after `k` failed rounds in a row. -/
theorem run_level {ϱ x₀ b : ℝ} (h1 : ϱ ≤ 1) {X : ℕ → ℝ} {s : ℕ} (k : ℕ)
    (hrun : ∀ i < k, (1 - ϱ) * X (s + i) + b ≤ X (s + i + 1)) :
    x₀ + (b - ϱ * x₀) * wSum (1 - ϱ) k + (1 - ϱ) ^ k * (X s - x₀) ≤ X (s + k) := by
  sorry

/-- **`N` failed rounds in a row bring the harm (the lemma in the proof of Proposition 11.24(b)).** From a level at or
above `x₀`, let `N` rounds in a row each bring at least `b` and recover by at most `ϱ`. Then the level passes the
threshold at the end of the last of them. -/
theorem run_brings_harm {ϱ x₀ b x : ℝ} (h1 : ϱ ≤ 1) {N : ℕ} (hN : Needs ϱ x₀ b x N)
    {X : ℕ → ℝ} {s : ℕ} (hs : x₀ ≤ X s) (hrun : ∀ i < N, (1 - ϱ) * X (s + i) + b ≤ X (s + i + 1)) :
    x < X (s + N) := by
  sorry

/-- (helper) At its worst the stock never falls below `x₀`. -/
theorem Worst.above {ϱ x₀ b : ℝ} (h1 : ϱ ≤ 1) (hβ : 0 ≤ b - ϱ * x₀) {D : Set ℕ} {X : ℕ → ℝ}
    (hX : Worst ϱ x₀ b D X) (t : ℕ) : x₀ ≤ X t := by
  sorry

/-- **The passive case: `b ≤ ϱ x` (Proposition 11.24(a)).** The level never passes the threshold, whatever the set `D`
of rounds in which the gate is down, every round included. -/
theorem passive_never {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (hx : x₀ ≤ x) (hb : b ≤ ϱ * x) {D : Set ℕ} {X : ℕ → ℝ}
    (hX : Stock ϱ x₀ b D X) (t : ℕ) : X t ≤ x := by
  sorry

/-- **`N` exists exactly when the harm is not passive.** -/
theorem needs_iff {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (hβ : 0 < b - ϱ * x₀) :
    (∃ N, Needs ϱ x₀ b x N) ↔ ϱ * x < b := by
  sorry

/-- (helper) `N` is at least one when there is headroom. -/
theorem Needs.pos {ϱ x₀ b x : ℝ} (hx : x₀ ≤ x) {N : ℕ} (hN : Needs ϱ x₀ b x N) : 1 ≤ N := by
  sorry

/-- With `N` as defined, `G = ⊤` is always a clear time: the harm needs `N` failures in all. -/
theorem Needs.clear_top {ϱ x₀ b x : ℝ} (hx : x₀ ≤ x) {N : ℕ} (hN : Needs ϱ x₀ b x N) :
    ClearTime ϱ x₀ b x N ⊤ := by
  sorry

/-- **A finite clear time exists** when recovery is positive and `β w(n − 1) < M`, strictly. -/
theorem clear_exists {ϱ x₀ b x : ℝ} (h0 : 0 < ϱ) (h1 : ϱ ≤ 1) (hβ : 0 < b - ϱ * x₀) {n : ℕ}
    (hn : (b - ϱ * x₀) * wSum (1 - ϱ) (n - 1) < x - x₀) : ∃ G : ℕ, ClearTime ϱ x₀ b x n G := by
  sorry

/-- The level when every bound is met with equality: it starts at `x₀`, recovers by exactly `ϱ` a round, and takes in
`b` in a failed round and `ϱ x₀` in any other. -/
noncomputable def lev (ϱ x₀ b : ℝ) (D : Set ℕ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => (1 - ϱ) * lev ϱ x₀ b D t + open Classical in if t ∈ D then b else ϱ * x₀

/-- (helper) The level after a failed round. -/
theorem lev_down {ϱ x₀ b : ℝ} {D : Set ℕ} {t : ℕ} (ht : t ∈ D) :
    lev ϱ x₀ b D (t + 1) = (1 - ϱ) * lev ϱ x₀ b D t + b := by
  sorry

/-- (helper) The level after a round in which the gate works. -/
theorem lev_up {ϱ x₀ b : ℝ} {D : Set ℕ} {t : ℕ} (ht : t ∉ D) :
    lev ϱ x₀ b D (t + 1) = (1 - ϱ) * lev ϱ x₀ b D t + ϱ * x₀ := by
  sorry

/-- The level with equality throughout is the stock at its worst. -/
theorem lev_worst (ϱ x₀ b : ℝ) (D : Set ℕ) : Worst ϱ x₀ b D (lev ϱ x₀ b D) := by
  sorry

/-- And it obeys the limits of the stock. -/
theorem lev_stock {ϱ x₀ b : ℝ} (h1 : ϱ ≤ 1) (hx0 : 0 ≤ x₀) (hβ : 0 ≤ b - ϱ * x₀) (D : Set ℕ) :
    Stock ϱ x₀ b D (lev ϱ x₀ b D) := by
  sorry

/-- (helper) `n` more failures after round `s` need rounds up to `s + n`. -/
theorem more_reach {D : Set ℕ} {G : ℕ∞} {L : ℕ} (hD : ∀ d ∈ D, d ≤ L) : ∀ {n s : ℕ}, s ≤ L → More D G n s → s + n ≤ L := by
  sorry

/-- **On the boundary `β w(N − 1) = M` no finite `G` is a clear time for `N` failures.** One failure, any number `g` of
quiet rounds, and then `N − 1` failures in a row bring the harm, with no episode of `N` failures in the sense of `g`. -/
theorem boundary_no_clear_time {ϱ x₀ b x : ℝ} (h1 : ϱ < 1) (hx0 : 0 ≤ x₀) (hβ : 0 < b - ϱ * x₀)
    {N : ℕ} (hN : 2 ≤ N) (hbd : (b - ϱ * x₀) * wSum (1 - ϱ) (N - 1) = x - x₀) (g : ℕ) :
    ∃ D : Set ℕ, Stock ϱ x₀ b D (lev ϱ x₀ b D) ∧ (∃ t, x < lev ϱ x₀ b D t) ∧ ¬ Episode D g N := by
  sorry

/-- **What to use on the boundary**: one failure fewer, with a finite clear time. -/
theorem boundary_clear {ϱ x₀ b x : ℝ} (h0 : 0 < ϱ) (h1 : ϱ < 1) (hβ : 0 < b - ϱ * x₀) {N : ℕ} (hN : 2 ≤ N)
    (hbd : (b - ϱ * x₀) * wSum (1 - ϱ) (N - 1) = x - x₀) : ∃ G : ℕ, ClearTime ϱ x₀ b x (N - 1) G := by
  sorry

/-- A stock for the examples: recovery two thirds, start `3`, `8` a failed round, threshold `10`. The harm needs two
failures, and one round is a clear time, so the failures must come in a row. -/
theorem example_stock : Needs (2 / 3) 3 8 10 2 ∧ ClearTime (2 / 3) 3 8 10 2 (1 : ℕ) := by
  sorry

/-- **Failures need not be in a row.** With recovery of a tenth, start `1/2`, `1/2` a failed round, and threshold `1`,
two failures bring the harm when they are two rounds apart, whatever happens between them. -/
theorem spaced_failures_harm {D : Set ℕ} {X : ℕ → ℝ} (hX : Worst (1 / 10) (1 / 2) (1 / 2) D X) {s : ℕ}
    (h1 : s ∈ D) (h3 : s + 2 ∈ D) : 1 < X (s + 3) := by
  sorry

/-! ### 2. Proposition 11.24(c): when the risk is bounded -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- The rounds in which the gate is down, along the path `ω`. -/
def downs (F : ℕ → Set Ω) (ω : Ω) : Set ℕ := {t | ω ∈ F t}

/-- Another failure comes after round `s`, within `G` rounds. -/
def Again (F : ℕ → Set Ω) (G : ℕ∞) (s : ℕ) : Set Ω := {ω | ∃ j, Near G s j ∧ ω ∈ F j}

/-- An episode begins in round `t`. -/
def BeginsAt (F : ℕ → Set Ω) (G : ℕ∞) (t : ℕ) : Set Ω := {ω | Begins (downs F ω) G t}

/-- (helper) **From a conditional chance to sets.** If the chance of `B` given `m` is at most `c` on `C`, then
`μ (A ∩ B) ≤ c μ A` for every `A ⊆ C` that `m` decides. -/
theorem cond_le_set {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {B C : Set Ω} (hB : MeasurableSet B)
    {c : ℝ} (h : ∀ᵐ ω ∂μ, ω ∈ C → (μ⟦B | m⟧) ω ≤ c) {A : Set Ω} (hA : MeasurableSet[m] A) (hAC : A ⊆ C) :
    μ (A ∩ B) ≤ ENNReal.ofReal c * μ A := by
  sorry

/-- (helper) The same for a lower bound, in real numbers. -/
theorem cond_ge_set {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {B C : Set Ω} (hB : MeasurableSet B)
    {c : ℝ} (h : ∀ᵐ ω ∂μ, ω ∈ C → c ≤ (μ⟦B | m⟧) ω) {A : Set Ω} (hA : MeasurableSet[m] A) (hAC : A ⊆ C) :
    c * μ.real A ≤ μ.real (A ∩ B) := by
  sorry

/-- (helper) Counting on from the first of the later failures. -/
theorem more_first {D : Set ℕ} {G : ℕ∞} {n s : ℕ} (h : More D G (n + 1) s) :
    ∃ j, Near G s j ∧ j ∈ D ∧ (∀ k, s < k → k < j → k ∉ D) ∧ More D G n j := by
  sorry

/-- (helper) What is known after round `t` decides whether an episode begins in round `t`. -/
theorem measurableSet_beginsAt (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t))
    (G : ℕ∞) (t : ℕ) : MeasurableSet[ℱ (t + 1)] (BeginsAt F G t) := by
  sorry

/-- (helper) **The tower step.** In a class `C` of failures that an episode does not leave, let the chance of another
failure be at most `R` after every failure from round `t₀` on, given any past. Then `n` more come with chance at most
`R ^ n`, given any past. -/
theorem more_bound (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t)) (G : ℕ∞)
    (C : ℕ → Set Ω)
    (hstay : ∀ ω s j, ω ∈ C s → Near G s j → ω ∈ F j → (∀ k, s < k → k < j → ω ∉ F k) → ω ∈ C j)
    (t₀ : ℕ) (R : ℝ≥0∞)
    (hR : ∀ s, t₀ ≤ s → ∀ A, MeasurableSet[ℱ (s + 1)] A → A ⊆ C s → μ (A ∩ Again F G s) ≤ R * μ A) :
    ∀ n s, t₀ ≤ s → ∀ A, MeasurableSet[ℱ (s + 1)] A → A ⊆ C s →
      μ (A ∩ {ω | More (downs F ω) G n s}) ≤ R ^ n * μ A := by
  sorry

/-- **Proposition 11.24(c), with kinds of episode.** The rounds are `0, 1, 2, …`; `ℱ t` is what is known before round
`t`, and the gate is down in round `t` on `F t`. Each failure has a kind, known once it has happened, and all failures
of one episode have the same kind (`hstay`: the next failure within `G` rounds keeps the kind). Suppose that, given
every past, an episode of kind `i` begins in round `t` with chance at most `p i t`, and that, given every past that
ends in a failure of kind `i` in a round `s ≥ t`, another failure comes within `G` rounds with chance at most `R i t`.
Then the chance that the level ever passes the threshold is at most `∑ i, ∑ t, p i t * R i t ^ (N − 1)`. -/
theorem kinds_bound [IsProbabilityMeasure μ] {ι : Type*} [Countable ι] (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω)
    (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t)) (kind : ℕ → Ω → ι)
    (hkind : ∀ t i, MeasurableSet[ℱ (t + 1)] {ω | ω ∈ F t ∧ kind t ω = i}) (G : ℕ∞)
    (hstay : ∀ ω s j, ω ∈ F s → Near G s j → ω ∈ F j → (∀ k, s < k → k < j → ω ∉ F k) → kind j ω = kind s ω)
    (p R : ι → ℕ → ℝ)
    (hp : ∀ i t, ∀ᵐ ω ∂μ, (μ⟦{ω | ω ∈ BeginsAt F G t ∧ kind t ω = i} | ℱ t⟧) ω ≤ p i t)
    (hR : ∀ i t s, t ≤ s → ∀ᵐ ω ∂μ, ω ∈ F s ∧ kind s ω = i → (μ⟦Again F G s | ℱ (s + 1)⟧) ω ≤ R i t)
    {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ} (hN : 1 ≤ N) (hG : ClearTime ϱ x₀ b x N G)
    (X : ℕ → Ω → ℝ) (hX : ∀ᵐ ω ∂μ, Stock ϱ x₀ b (downs F ω) fun t => X t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ∑' i, ∑' t, ENNReal.ofReal (p i t * R i t ^ (N - 1)) := by
  sorry

/-- **Proposition 11.24(c): how long a gate lasts.** The rounds are `0, 1, 2, …`; `ℱ t` is what is known before round
`t`, and the gate is down in round `t` on `F t`. Suppose that, given every past, an episode begins in round `t` with
chance at most `p t`, and that, given every past that ends in a failure in a round `s ≥ t`, another failure comes
within `G` rounds with chance at most `R t`. Then the chance that the level ever passes the threshold is at most `∑ t,
p t * R t ^ (N − 1)`. The sum may be infinite, and then nothing is claimed. -/
theorem gate_bound [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω)
    (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t)) (G : ℕ∞) (p R : ℕ → ℝ)
    (hp : ∀ t, ∀ᵐ ω ∂μ, (μ⟦BeginsAt F G t | ℱ t⟧) ω ≤ p t)
    (hR : ∀ t s, t ≤ s → ∀ᵐ ω ∂μ, ω ∈ F s → (μ⟦Again F G s | ℱ (s + 1)⟧) ω ≤ R t)
    {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ} (hN : 1 ≤ N) (hG : ClearTime ϱ x₀ b x N G)
    (X : ℕ → Ω → ℝ) (hX : ∀ᵐ ω ∂μ, Stock ϱ x₀ b (downs F ω) fun t => X t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ∑' t, ENNReal.ofReal (p t * R t ^ (N - 1)) := by
  sorry

/-! ### 3. Proposition 11.24(b): when the harm is certain -/

/-- **A gate that fails at least this often.** Given every past, it goes down in round `t + 1` with chance at least
`p (t + 1)` when it was up in round `t`, and at least `r (t + 1)` when it was down. Nothing is asked of round `0`. -/
structure FailsAtLeast (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (p r : ℕ → ℝ) : Prop where
  known : ∀ t, MeasurableSet[ℱ (t + 1)] (F t)
  up : ∀ t, ∀ᵐ ω ∂μ, ω ∉ F t → p (t + 1) ≤ (μ⟦F (t + 1) | ℱ (t + 1)⟧) ω
  down : ∀ t, ∀ᵐ ω ∂μ, ω ∈ F t → r (t + 1) ≤ (μ⟦F (t + 1) | ℱ (t + 1)⟧) ω

/-- `N` failed rounds in a row are complete within the first `m` rounds. -/
def RunBy (F : ℕ → Set Ω) (N m : ℕ) : Set Ω := {ω | ∃ s, s + N ≤ m ∧ ∀ i < N, ω ∈ F (s + i)}

omit mΩ in
/-- (helper) A run that has come by one round has come by every later one. -/
theorem runBy_mono (F : ℕ → Set Ω) (N : ℕ) : Monotone (RunBy F N) := by
  sorry

/-- (helper) The first `m` rounds decide whether a run was complete within them. -/
theorem measurableSet_runBy (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (hF : ∀ t, MeasurableSet[ℱ (t + 1)] (F t))
    (N m : ℕ) : MeasurableSet[ℱ m] (RunBy F N m) := by
  sorry

/-- (helper) After a failed round, `k` more follow at once with chance at least `ρ ^ k`. -/
theorem run_from_down [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ}
    (hF : FailsAtLeast μ ℱ F p r) {ρ : ℝ} (hρ : 0 ≤ ρ) : ∀ k s, (∀ i < k, ρ ≤ r (s + 1 + i)) →
    ∀ A, MeasurableSet[ℱ (s + 1)] A → A ⊆ F s →
      ρ ^ k * μ.real A ≤ μ.real (A ∩ {ω | ∀ i < k, ω ∈ F (s + 1 + i)}) := by
  sorry

/-- (helper) After a round with the gate up, `N` failed rounds follow at once with chance at least `π ρ ^ (N − 1)`. -/
theorem run_from_up [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ}
    (hF : FailsAtLeast μ ℱ F p r) {π ρ : ℝ} (hρ : 0 ≤ ρ) {N : ℕ} (hN : 1 ≤ N) (s : ℕ)
    (hp : π ≤ p (s + 1)) (hr : ∀ i < N - 1, ρ ≤ r (s + 1 + 1 + i)) {A : Set Ω} (hA : MeasurableSet[ℱ (s + 1)] A)
    (hAF : A ⊆ (F s)ᶜ) :
    π * ρ ^ (N - 1) * μ.real A ≤ μ.real (A ∩ {ω | ∀ i < N, ω ∈ F (s + 1 + i)}) := by
  sorry

omit mΩ in
/-- (helper) Set algebra. -/
theorem inter_sdiff_swap (A R B : Set Ω) : (A ∩ R) \ B = (A \ B) ∩ R := by
  sorry

/-- (helper) Either the outage lasts, or it ends and a new one of full length may follow. With chances that never rise
and `k` more failures needed, a run is complete by round `T` with chance at least `p T * r T ^ (N − 1)`. -/
theorem run_from_down_or_up [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ}
    (hF : FailsAtLeast μ ℱ F p r) (hpa : Antitone p) (hra : Antitone r) (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ t, r t ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (T : ℕ) : ∀ k s, k < N → s + k + N ≤ T →
    ∀ A, MeasurableSet[ℱ (s + 1)] A → (∀ ω ∈ A, ∃ a, a + (N - k) = s + 1 ∧ ∀ i < N - k, ω ∈ F (a + i)) →
      p T * r T ^ (N - 1) * μ.real A ≤ μ.real (A ∩ RunBy F N (T + 1)) := by
  sorry

/-- (helper) **Given any past, the harm comes within `2 N` rounds with chance at least `p T * r T ^ (N − 1)`**, where
`T` is the end of the block. -/
theorem run_soon [IsFiniteMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ}
    (hF : FailsAtLeast μ ℱ F p r) (hpa : Antitone p) (hra : Antitone r) (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ t, r t ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (s : ℕ) {A : Set Ω}
    (hA : MeasurableSet[ℱ (s + 1)] A) : p (s + 2 * N) * r (s + 2 * N) ^ (N - 1) * μ.real A
      ≤ μ.real (A ∩ RunBy F N (s + 2 * N + 1)) := by
  sorry

/-- (helper) A chance that shrinks by a factor `1 − c j` at each step, with `∑ c j` infinite, goes to zero. -/
theorem shrinks_to_zero (a c : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hc : ∀ j, 0 ≤ c j)
    (h : ∀ j, a (j + 1) ≤ a j - c j * a j) (hs : ¬ Summable c) : Tendsto a atTop (𝓝 0) := by
  sorry

/-- (helper) A sequence that never rises and has an infinite sum still has one when only every `d`-th term counts. -/
theorem not_summable_blocks (c : ℕ → ℝ) (hc : ∀ t, 0 ≤ c t) (ha : Antitone c) (d : ℕ) (hd : 1 ≤ d)
    (hs : ¬ Summable c) : ¬ Summable fun j => c (d * (j + 1)) := by
  sorry

/-- **A long enough outage comes.** The chances never rise and `∑ p t * r t ^ (N − 1)` is infinite. Then `N` failed
rounds in a row come, almost surely. -/
theorem run_certain [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ}
    (hF : FailsAtLeast μ ℱ F p r) (hpa : Antitone p) (hra : Antitone r) (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ t, r t ∈ Set.Icc (0 : ℝ) 1) {N : ℕ} (hN : 1 ≤ N) (hs : ¬ Summable fun t => p t * r t ^ (N - 1)) :
    ∀ᵐ ω ∂μ, ∃ s, ∀ i < N, ω ∈ F (s + i) := by
  sorry

/-- **Proposition 11.24(b): certain harm.** The chances `p` and `r` never rise. Given every past, the gate goes down
with chance at least `p t` after a round in which it was up, and at least `r t` after a round in which it was down. The
stock is at its worst: each failed round brings at least `b`, each other round at least `ϱ x₀`, recovery is at most
`ϱ`, and the start is at least `x₀`. If `∑ p t * r t ^ (N − 1)` is infinite, the level passes the threshold, almost
surely. -/
theorem harm_certain [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ}
    (hF : FailsAtLeast μ ℱ F p r) (hpa : Antitone p) (hra : Antitone r) (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ t, r t ∈ Set.Icc (0 : ℝ) 1) {ϱ x₀ b x : ℝ} (h1 : ϱ ≤ 1) (hβ : 0 ≤ b - ϱ * x₀) (hx : x₀ ≤ x) {N : ℕ}
    (hN : Needs ϱ x₀ b x N) (hs : ¬ Summable fun t => p t * r t ^ (N - 1))
    (X : ℕ → Ω → ℝ) (hX : ∀ᵐ ω ∂μ, Worst ϱ x₀ b (downs F ω) fun t => X t ω) : ∀ᵐ ω ∂μ, ∃ t, x < X t ω := by
  sorry

/-- **When nothing improves, harm that is not passive is certain.** With fixed positive chances, a gate behind which
the stock is at its worst fails in the end, for every headroom. -/
theorem steady_gate_harm_certain [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℝ}
    (hF : FailsAtLeast μ ℱ F (fun _ => p) fun _ => r) (hp : 0 < p) (hp1 : p ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (hβ : 0 < b - ϱ * x₀) (hx : x₀ ≤ x) (hb : ϱ * x < b)
    (X : ℕ → Ω → ℝ) (hX : ∀ᵐ ω ∂μ, Worst ϱ x₀ b (downs F ω) fun t => X t ω) : ∀ᵐ ω ∂μ, ∃ t, x < X t ω := by
  sorry

/-! ### 4. Examples: what each hypothesis is for -/

/-- **A gate whose true chances are `p` and `r`.** Given every past, it goes down in round `t` with chance exactly `p t`
after a round in which it was up (and in round `0`), and exactly `r t` after a round in which it was down. -/
structure FailsExactly (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (F : ℕ → Set Ω) (p r : ℕ → ℝ) : Prop where
  known : ∀ t, MeasurableSet[ℱ (t + 1)] (F t)
  first : ∀ᵐ ω ∂μ, (μ⟦F 0 | ℱ 0⟧) ω = p 0
  up : ∀ t, ∀ᵐ ω ∂μ, ω ∉ F t → (μ⟦F (t + 1) | ℱ (t + 1)⟧) ω = p (t + 1)
  down : ∀ t, ∀ᵐ ω ∂μ, ω ∈ F t → (μ⟦F (t + 1) | ℱ (t + 1)⟧) ω = r (t + 1)

/-- (helper) Exact chances are in particular lower bounds. -/
theorem FailsExactly.atLeast {ℱ : Filtration ℕ mΩ} {F : ℕ → Set Ω} {p r : ℕ → ℝ} (h : FailsExactly μ ℱ F p r) :
    FailsAtLeast μ ℱ F p r := by
  sorry

/-- (helper) Two events that agree on `S`, which `m` decides, have the same conditional chance on `S`. -/
theorem cond_congr_on {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {S B E : Set Ω}
    (hS : MeasurableSet[m] S) (hB : MeasurableSet B) (hE : MeasurableSet E) (h : S ∩ B = S ∩ E) :
    ∀ᵐ ω ∂μ, ω ∈ S → (μ⟦B | m⟧) ω = (μ⟦E | m⟧) ω := by
  sorry

/-- (helper) One uniform draw from the unit interval for each round. -/
noncomputable def draws : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => volume.restrict (Set.Icc (0 : ℝ) 1)

/-- (helper) The uniform law on the unit interval is a probability law. -/
instance unit_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩

/-- (helper) The law of the draws is a probability law. -/
instance draws_prob : IsProbabilityMeasure draws := by unfold draws; infer_instance

/-- (helper) What the draws of the rounds before `t` decide. -/
def before : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq t := ⨆ i ∈ Set.Iio t, MeasurableSpace.comap (fun ω : ℕ → ℝ => ω i) inferInstance
  mono' _ _ h := biSup_mono fun _ hi => lt_of_lt_of_le hi h
  le' _ := iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

/-- (helper) The gate that is down in round `t` when that round's draw is at most `p t`, or at most `r t` after a
failed round. -/
def gate (p r : ℕ → ℝ) : ℕ → Set (ℕ → ℝ)
  | 0 => {ω | ω 0 ≤ p 0}
  | t + 1 => (gate p r t ∩ {ω | ω (t + 1) ≤ r (t + 1)}) ∪ ((gate p r t)ᶜ ∩ {ω | ω (t + 1) ≤ p (t + 1)})

/-- (helper) A round's draw is not known before the round. -/
theorem draw_cond (t : ℕ) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂draws, (draws⟦{ω : ℕ → ℝ | ω t ≤ c} | before t⟧) ω = c := by
  sorry

/-- **Every pair of schedules has a gate.** For all chances `p` and `r` in `[0, 1]` there is a gate whose true chances,
given every past, are `p` and `r`. -/
theorem gate_exact (p r : ℕ → ℝ) (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1) (hr : ∀ t, r t ∈ Set.Icc (0 : ℝ) 1) :
    FailsExactly draws before (gate p r) p r := by
  sorry

/-- **"Never rise" is needed, first example: an infinite sum, and no harm.** Take any stock whose harm needs `N ≥ 2`
failures and has a finite clear time `G`. Let the chances be `1/2` in every round divisible by `G + 1`, after a round
of either kind, and `0` in every other round. Then `∑ p t * r t ^ (N − 1)` is infinite, and the level never passes the
threshold. For `G = 1` these are the even rounds. (With a longer clear time the even rounds do not serve: see
`even_rounds_can_harm`.) -/
theorem never_rise_needed {ϱ x₀ b x : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (hx0 : 0 ≤ x₀) (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ}
    (hN : 2 ≤ N) {G : ℕ} (hG : ClearTime ϱ x₀ b x N G) (p : ℕ → ℝ)
    (hpdef : p = fun t => if G + 1 ∣ t then 1 / 2 else 0) :
    (¬ Summable fun t => p t * p t ^ (N - 1)) ∧ FailsExactly draws before (gate p p) p p ∧
      ∀ᵐ ω ∂draws, ∀ t, lev ϱ x₀ b (downs (gate p p) ω) t ≤ x := by
  sorry

/-- **The even rounds serve only when one round is a clear time.** With recovery of a tenth, start `1/2`, `1/2` a failed
round, and threshold `1`, the harm needs two failures. Let the gate fail with chance `1/2` in every even round and never
in an odd one. After three rounds the level is above the threshold with chance at least `1/4`. -/
theorem even_rounds_can_harm (p : ℕ → ℝ) (hpdef : p = fun t => if 1 + 1 ∣ t then 1 / 2 else 0) :
    Needs (1 / 10) (1 / 2) (1 / 2) 1 2 ∧ FailsExactly draws before (gate p p) p p ∧
      1 / 4 ≤ draws.real {ω | 1 < lev (1 / 10) (1 / 2) (1 / 2) (downs (gate p p) ω) 3} := by
  sorry

/-- **"Never rise" is needed, second example: a sum of zero, and certain harm.** Take any harm that needs `N ≥ 2`
failures, and the stock at its worst. Let a failure begin only in rounds divisible by `N`, with chance `1/2`, and let
it go on in every other round, with chance `1/2`. Every term `p t * r t ^ (N − 1)` is zero, and the level passes the
threshold, almost surely. For `N = 2` these are the even and the odd rounds. -/
theorem zero_sum_certain_harm {ϱ x₀ b x : ℝ} (h1 : ϱ ≤ 1) (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ} (hN2 : 2 ≤ N)
    (hN : Needs ϱ x₀ b x N) (p r : ℕ → ℝ) (hpdef : p = fun t => if N ∣ t then 1 / 2 else 0)
    (hrdef : r = fun t => if N ∣ t then 0 else 1 / 2) :
    (∀ t, p t * r t ^ (N - 1) = 0) ∧ FailsExactly draws before (gate p r) p r ∧
      ∀ᵐ ω ∂draws, ∃ t, x < lev ϱ x₀ b (downs (gate p r) ω) t := by
  sorry

/-- **With kinds, the kind belongs to the whole episode.** Count the failures of each kind apart, and the bound is
false. Two failures in a row, of two different kinds, bring the harm of `example_stock`, which needs two. Yet no
failure of either kind is ever followed by another of its own kind, so the sum over the kinds is zero. -/
theorem kinds_apart_fail : ∃ (F : Bool → ℕ → Set Unit) (p R : Bool → ℕ → ℝ) (X : ℕ → ℝ),
    (∀ i t, ∀ᵐ ω ∂(Measure.dirac ()), ((Measure.dirac ())⟦BeginsAt (F i) (1 : ℕ) t | ⊤⟧) ω ≤ p i t) ∧
    (∀ i t s, t ≤ s → ∀ᵐ ω ∂(Measure.dirac ()), ω ∈ F i s →
      ((Measure.dirac ())⟦Again (F i) (1 : ℕ) s | ⊤⟧) ω ≤ R i t) ∧
    ClearTime (2 / 3) 3 8 10 2 (1 : ℕ) ∧ (∀ ω, Stock (2 / 3) 3 8 (downs (fun t => ⋃ i, F i t) ω) X) ∧
    ∑' i, ∑' t, ENNReal.ofReal (p i t * R i t ^ (2 - 1)) = 0 ∧ ∃ t, 10 < X t := by
  sorry

/-! ### 5. The exact law, for any dependence -/

section ExactLaw

variable {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)]

/-- What was drawn in the rounds up to `n`. `E n` is the space of what round `n` can bring: any measurable space. -/
abbrev Past (E : ℕ → Type*) (n : ℕ) : Type _ := (i : Finset.Iic n) → E i

/-- The path up to round `n`. -/
abbrev past (n : ℕ) (ω : (n : ℕ) → E n) : Past E n := Preorder.frestrictLe n ω

/-- `h`: the chance, given the past `z` up to round `n`, that the harm comes in the next round. `κ n z` is the law of
the next round given `z`, and `H n` is the set of pairs of a past and a next outcome that are the harm. -/
noncomputable def harmChance (κ : (n : ℕ) → Kernel (Past E n) (E (n + 1))) (H : (n : ℕ) → Set (Past E n × E (n + 1)))
    (n : ℕ) (z : Past E n) : ℝ≥0∞ := κ n z {y | (z, y) ∈ H n}

variable (κ : (n : ℕ) → Kernel (Past E n) (E (n + 1))) [∀ n, IsMarkovKernel (κ n)]
  (H : (n : ℕ) → Set (Past E n × E (n + 1)))

/-- **The law `Q`, round by round**: each round is drawn as before, but conditioned on no harm in that round. -/
noncomputable def safeLaw (hH : ∀ n, MeasurableSet (H n)) (_h1 : ∀ n z, harmChance κ H n z < 1) (n : ℕ) :
    Kernel (Past E n) (E (n + 1)) where
  toFun z := ProbabilityTheory.cond (κ n z) {y | (z, y) ∉ H n}
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h : ∀ z, ProbabilityTheory.cond (κ n z) {y | (z, y) ∉ H n} s
        = (κ n z (Prod.mk z ⁻¹' (H n)ᶜ))⁻¹ * κ n z (Prod.mk z ⁻¹' ((H n)ᶜ ∩ Prod.snd ⁻¹' s)) := fun z =>
      ProbabilityTheory.cond_apply (measurable_prodMk_left (hH n).compl) _ _
    simp_rw [h]
    exact (Kernel.measurable_kernel_prodMk_left (hH n).compl).inv.mul
      (Kernel.measurable_kernel_prodMk_left ((hH n).compl.inter (measurable_snd hs)))

/-- (helper) The chance of no harm in the next round is `1 − h`. -/
theorem one_sub_harmChance (hH : ∀ n, MeasurableSet (H n)) (n : ℕ) (z : Past E n) :
    κ n z {y | (z, y) ∉ H n} = 1 - harmChance κ H n z := by
  sorry

/-- (helper) `safeLaw` is a probability law at every state. -/
instance safeLaw_markov (hH : ∀ n, MeasurableSet (H n)) (h1 : ∀ n z, harmChance κ H n z < 1) (n : ℕ) :
    IsMarkovKernel (safeLaw κ H hH h1 n) := by
  refine ⟨fun z => cond_isProbabilityMeasure ?_⟩
  rw [one_sub_harmChance κ H hH]
  exact (tsub_pos_of_lt (h1 n z)).ne'

/-- (helper) Drawing one more round. -/
theorem lintegral_next (x₀ : Past E 0) (n : ℕ) (g : Past E n × E (n + 1) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ ω, g (past n ω, ω (n + 1)) ∂(Kernel.traj κ 0 x₀)
      = ∫⁻ ω, ∫⁻ y, g (past n ω, y) ∂(κ n (past n ω)) ∂(Kernel.traj κ 0 x₀) := by
  sorry

/-- (helper) A past and a next outcome make a longer past. -/
def glue (n : ℕ) (a : Past E n × E (n + 1)) : Past E (n + 1) := fun i =>
  if h : (i : ℕ) ≤ n then a.1 ⟨i, Finset.mem_Iic.2 h⟩
  else (le_antisymm (Nat.succ_le_of_lt (not_le.1 h)) (Finset.mem_Iic.1 i.2) : n + 1 = (i : ℕ)) ▸ a.2

omit [∀ n, MeasurableSpace (E n)] in
/-- (helper) The past and the next outcome make the next past. -/
theorem glue_past (n : ℕ) (ω : (n : ℕ) → E n) : glue n (past n ω, ω (n + 1)) = past (n + 1) ω := by
  sorry

/-- (helper) Joining the next outcome to the past is measurable. -/
theorem measurable_glue (n : ℕ) : Measurable (glue (E := E) n) := by
  sorry

/-- (helper) No harm in the rounds up to `T`, as a set of pasts. -/
def quiet (T : ℕ) : Set (Past E T) :=
  {z | ∀ n, ∀ h : n < T, (Preorder.frestrictLe₂ h.le z, z ⟨n + 1, Finset.mem_Iic.2 h⟩) ∉ H n}

omit [∀ n, IsMarkovKernel (κ n)] in
/-- (helper) No harm by round `T` is an event. -/
theorem measurableSet_quiet (hH : ∀ n, MeasurableSet (H n)) (T : ℕ) : MeasurableSet (quiet H T) := by
  sorry

/-- (helper) The product of the `1 − h` up to round `T`, as a function of the past. -/
noncomputable def survival (T : ℕ) (z : Past E T) : ℝ≥0∞ :=
  ∏ n ∈ range T, if h : n ≤ T then 1 - harmChance κ H n (Preorder.frestrictLe₂ h z) else 1

omit [∀ n, IsMarkovKernel (κ n)] in
/-- (helper) The chance of no harm along a history, as a product over its rounds. -/
theorem survival_past (T : ℕ) (ω : (n : ℕ) → E n) :
    survival κ H T (past T ω) = ∏ n ∈ range T, (1 - harmChance κ H n (past n ω)) := by
  sorry

/-- (helper) The chance of harm in a round is a measurable function of the past. -/
theorem measurable_harmChance (hH : ∀ n, MeasurableSet (H n)) (n : ℕ) : Measurable (harmChance κ H n) := by
  sorry

/-- (helper) The product of the chances of no harm is a measurable function of the past. -/
theorem measurable_survival (hH : ∀ n, MeasurableSet (H n)) (T : ℕ) : Measurable (survival κ H T) := by
  sorry

/-- (helper) One round under the conditioned law, times the chance of no harm, is that round on the harmless
outcomes. -/
theorem safeLaw_lintegral (hH : ∀ n, MeasurableSet (H n)) (h1 : ∀ n z, harmChance κ H n z < 1) (n : ℕ)
    (z : Past E n) (g : E (n + 1) → ℝ≥0∞) :
    (1 - harmChance κ H n z) * ∫⁻ y, g y ∂(safeLaw κ H hH h1 n z) = ∫⁻ y in {y | (z, y) ∉ H n}, g y ∂(κ n z) := by
  sorry

/-- (helper) **The change of law up to round `T`.** -/
theorem change_of_law (hH : ∀ n, MeasurableSet (H n)) (h1 : ∀ n z, harmChance κ H n z < 1) (x₀ : Past E 0) :
    ∀ (T : ℕ) (f : Past E T → ℝ≥0∞), Measurable f →
      ∫⁻ ω, (quiet H T).indicator f (past T ω) ∂(Kernel.traj κ 0 x₀)
        = ∫⁻ ω, survival κ H T (past T ω) * f (past T ω) ∂(Kernel.traj (safeLaw κ H hH h1) 0 x₀) := by
  sorry

/-- **The exact chance of no harm, for any dependence.** Each round is drawn from a law that depends on the whole past
in any way (`κ`), the harm may depend on the whole past too (`H`), and given any past it comes in the next round with
chance `h < 1`. Let `Q` be the law under which each round is drawn as before, but conditioned on no harm in that round.
Then the chance that the harm never comes is the mean, under `Q`, of the infinite product of the `1 − h`. The products
fall, so their limit is their least bound. If only the first harm counts, let `H n` hold no past that has met it
already. -/
theorem no_harm_exact (hH : ∀ n, MeasurableSet (H n)) (h1 : ∀ n z, harmChance κ H n z < 1) (x₀ : Past E 0) :
    Kernel.traj κ 0 x₀ {ω | ∀ n, (past n ω, ω (n + 1)) ∉ H n}
      = ∫⁻ ω, ⨅ T, ∏ n ∈ range T, (1 - harmChance κ H n (past n ω)) ∂(Kernel.traj (safeLaw κ H hH h1) 0 x₀) := by
  sorry

/-- (helper) A product of numbers `1 − h` with every `h < 1` falls to zero exactly when the `h` have an infinite
sum. -/
theorem prod_zero_iff (h : ℕ → ℝ≥0∞) (h1 : ∀ n, h n < 1) :
    ⨅ T, ∏ n ∈ range T, (1 - h n) = 0 ↔ ∑' n, h n = ⊤ := by
  sorry

/-- **When harm is certain, for any dependence.** With the laws of `no_harm_exact`, the harm comes for
certain exactly when, under `Q`, the chances `h` have an infinite sum along almost every path. -/
theorem harm_certain_iff (hH : ∀ n, MeasurableSet (H n)) (h1 : ∀ n z, harmChance κ H n z < 1) (x₀ : Past E 0) :
    (∀ᵐ ω ∂(Kernel.traj κ 0 x₀), ∃ n, (past n ω, ω (n + 1)) ∈ H n) ↔
      ∀ᵐ ω ∂(Kernel.traj (safeLaw κ H hH h1) 0 x₀), ∑' n, harmChance κ H n (past n ω) = ⊤ := by
  sorry

end ExactLaw

/-! ### 6. What drills cannot show -/

/-- **No bound from a record that two worlds share.** `P w` is the law, in the world `w`, of the whole record: drills,
and rounds up to the first real failure. `last w` is the chance there that a real failure lasts. Suppose that for each
world the class has another with the same law of the record in which real failures always last. Then a bound `L`,
computed from the record and wrong with chance at most `δ` in every world of the class, is below `1` with chance at
most `δ` in every one of them. -/
theorem no_bound_from_record {W 𝓡 : Type*} [MeasurableSpace 𝓡] (P : W → Measure 𝓡) (last : W → ℝ)
    (hw : ∀ w, ∃ w', P w' = P w ∧ last w' = 1) (L : 𝓡 → ℝ) (δ : ℝ≥0∞) (hL : ∀ w, P w {y | L y < last w} ≤ δ) (w : W) :
    P w {y | L y < 1} ≤ δ := by
  sorry

/-- The round of the first failure, or `⊤` if there is none. It tells everything about the gate up to then. -/
noncomputable def firstFail (F : ℕ → Set Ω) (ω : Ω) : ℕ∞ := ⨅ (t : ℕ) (_ : ω ∈ F t), (t : ℕ∞)

/-- (helper) The first failure is the first draw of at most `p`, however long failures last. -/
theorem firstFail_gate (p r : ℕ → ℝ) (ω : ℕ → ℝ) :
    firstFail (gate p r) ω = ⨅ (t : ℕ) (_ : ω t ≤ p t), (t : ℕ∞) := by
  sorry

/-- **Drills certify no bound on real failures without a premise (the text after Proposition 11.24).** In the world `ℓ`
the real gate is `gate p ℓ`: it fails with the chances `p t`, and each real failure goes on for another round with
chance `ℓ`, given every past (`gate_exact`). The record holds the results of any drills, with any law `ρ`, and the
round of the first real failure, `⊤` if there is none; its law is the same in every world. `S` is the set of worlds
that are not excluded beforehand. If `S` holds the world in which real failures always last, then a bound `L` on `ℓ`,
computed from the record and wrong with chance at most `δ` in the worlds of `S`, is below `1` with chance at most `δ`
in every world, however many drills there were and however many passed. -/
theorem drills_certify_no_bound {𝓓 : Type*} [MeasurableSpace 𝓓] (ρ : Measure 𝓓) (p : ℕ → ℝ) (S : Set ℝ)
    (hS : (1 : ℝ) ∈ S) (L : 𝓓 × ℕ∞ → ℝ) (δ : ℝ≥0∞)
    (hL : ∀ ℓ ∈ S, (ρ.prod draws) {a | L (a.1, firstFail (gate p fun _ => ℓ) a.2) < ℓ} ≤ δ) (ℓ : ℝ) :
    (ρ.prod draws) {a | L (a.1, firstFail (gate p fun _ => ℓ) a.2) < 1} ≤ δ := by
  sorry

end Veil.JoinedLaw
