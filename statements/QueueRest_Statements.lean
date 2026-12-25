/-
veil: release 57, waits for review taken first in, first out, the choice of a judge, and two readings (Propositions
13.1, 13.3, 13.8, 13.9, 13.12(b), and S10.5). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/QueueRest.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Streamline
import Veil.Measured

/-!
# Veil.QueueRest: from a count of work to a wait, and from an expected value to a choice

1. **Review under a flood (Propositions 13.1 and 13.3).** A `Review` is a record of requests: which are admitted in
   round `j` (`adm j`), how much work each takes (`size k`), and how much of it is done before round `t` (`done k t`).
   The work admitted, completed, and waiting (`admitted`, `completed`, `waiting`) are sums over the requests, so the
   recursion of the backlog is proved (`waiting_succ`), not assumed. `Fifo` is the discipline of the paper: no seat is
   on later work while earlier work is unfinished. Under the premises of Proposition 13.1, `fifo_wait`: every request
   admitted in round `u` is finished by the first round at or after `u + 1 + T + Y₀/Ω`, so it waits at most
   `⌈T + Y₀/Ω⌉` rounds after the end of its round; `decided_before_effect` is Proposition 13.3. Where each review stays
   on a seat and only the starts are in order (`StartsInOrder`), `start_wait` bounds when a review starts and when it
   ends.
2. **The choice of a judge (Propositions 13.8 and 13.9).** On a probability space, `P` is the event that a case is
   planted, `K ⊆ P` that the judge recognizes it, `O` that it offers a wrong decision; the judge knows that `Kᶜ ∩ O`
   holds. `wrongValue` is the expected payoff of the wrong decision given that, `Best v d` says that the decision `d`
   has a greatest expected value. `judge_choice_opportunity` (13.9) and `judge_choice` (13.8): the correct decision is
   the only best one exactly above the threshold; at the threshold both are best, and the judge's tie rule decides;
   below it only the wrong one is. `no_share_moves_the_judge`: the cases in which no share of plants works.
   `outweighed_gains`: the bribes that a share of plants outweighs.
3. **Proposition 13.12(b):** `substitution_law`, `substitution_beats_plants`, and `invariance_is_needed`.
4. **Proposition S10.5, part 2:** `opposite_signs`, for any load that the change moves past the loads tried, and
   `no_verdict_from_the_trial`; `same_sign_when_observed` is the other case.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Veil.QueueRest

/-! ### 1. Review, first in, first out -/

/-- (definition) What review does with the requests it receives: `adm j` are the requests admitted in round `j`,
`size k` the units of work that request `k` takes, and `done k t` the units of it done before round `t`, that is by the
end of round `t − 1`. Nothing is done on a request before its round of admission, and what is done is not undone. -/
structure Review (κ : Type*) where
  /-- the requests admitted in a round -/
  adm : ℕ → Finset κ
  /-- the work a request takes -/
  size : κ → ℝ
  /-- the work done on a request before a round -/
  done : κ → ℕ → ℝ
  done_nonneg : ∀ k t, 0 ≤ done k t
  done_le : ∀ k t, done k t ≤ size k
  done_mono : ∀ k, Monotone (done k)
  done_before : ∀ j, ∀ k ∈ adm j, done k j = 0

variable {κ : Type*}

/-- (definition) The work admitted in round `j`, `a_j`. -/
def admitted (R : Review κ) (j : ℕ) : ℝ := ∑ k ∈ R.adm j, R.size k

/-- (definition) The work completed in round `j`, `c_j`, over all requests admitted by then. -/
def completed (R : Review κ) (j : ℕ) : ℝ := ∑ i ∈ range (j + 1), ∑ k ∈ R.adm i, (R.done k (j + 1) - R.done k j)

/-- (definition) The work that waits at the start of round `t`, `Q_t`: admitted before it and not done. -/
def waiting (R : Review κ) (t : ℕ) : ℝ := ∑ i ∈ range t, ∑ k ∈ R.adm i, (R.size k - R.done k t)

/-- (definition) First in, first out, with no seat on later work while earlier work is unfinished: if anything is done
in round `j` on a request admitted in a later round, every request admitted before it is finished by the end of round
`j`. Requests of one round may be taken in any order. -/
def Fifo (R : Review κ) : Prop :=
  ∀ i i', i < i' → ∀ k ∈ R.adm i, ∀ k' ∈ R.adm i', ∀ j, R.done k' j < R.done k' (j + 1) → R.done k (j + 1) = R.size k

/-- (definition) Reviews start in the order of admission, while each may stay on its seat as others start: if anything
is done in round `j` on a request admitted in a later round, every request admitted before it, if it takes any work, has
been started by the end of round `j`. -/
def StartsInOrder (R : Review κ) : Prop :=
  ∀ i i', i < i' → ∀ k ∈ R.adm i, ∀ k' ∈ R.adm i', ∀ j, R.done k' j < R.done k' (j + 1) → 0 < R.size k →
    0 < R.done k (j + 1)

/-- **The completed work, counted by request:** what review completes before round `t` is what is done by then on the
requests admitted before `t`. -/
theorem sum_completed (R : Review κ) (t : ℕ) :
    ∑ j ∈ range t, completed R j = ∑ i ∈ range t, ∑ k ∈ R.adm i, R.done k t := by
  sorry

/-- **The backlog moves as in Proposition 13.1:** nothing waits at the start, `Q_{t+1} = Q_t + a_t − c_t`, and the
backlog is never negative. -/
theorem waiting_succ (R : Review κ) :
    waiting R 0 = 0 ∧ (∀ t, waiting R (t + 1) = waiting R t + admitted R t - completed R t) ∧ ∀ t, 0 ≤ waiting R t := by
  sorry

/-- (helper) If something is done on a request before round `t`, it is done in some round `j < t`. -/
theorem worked_in_a_round (R : Review κ) (i : ℕ) (k : κ) (hk : k ∈ R.adm i) (t : ℕ) (h : 0 < R.done k t) :
    ∃ j < t, R.done k j < R.done k (j + 1) := by
  sorry

/-- (helper) If review has completed as much work before round `t` as was admitted up to round `u < t`, and nothing is
done before `t` on what was admitted later, then every request admitted up to round `u` is finished. -/
theorem all_finished (R : Review κ) (u t : ℕ) (hut : u < t)
    (hc : ∑ j ∈ range (u + 1), admitted R j ≤ ∑ j ∈ range t, completed R j)
    (hidle : ∀ i, u < i → ∀ k ∈ R.adm i, R.done k t = 0) : ∀ k ∈ R.adm u, R.done k t = R.size k := by
  sorry

/-- **From a count of work to a wait (Proposition 13.1).** Let what is admitted over any `x` rounds be at most
`Y₀ + Y₁ x`; let review, over every stretch of rounds that starts with nothing waiting and throughout which work waits,
complete at least `Ω > 0` a round after a delay `T`; and let `Y₁ ≤ Ω`. Taken first in, first out, every request
admitted in round `u` is finished before every round `t ≥ u + 1 + T + Y₀/Ω`. -/
theorem fifo_wait (R : Review κ) (Y0 Y1 Ω T : ℝ)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Ico s t, admitted R j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → waiting R s = 0 → (∀ j, s < j → j ≤ t → 0 < waiting R j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Ico s t, completed R j)
    (hΩ0 : 0 < Ω) (hΩ : Y1 ≤ Ω) (hT : 0 ≤ T) (hfifo : Fifo R) (u : ℕ) (k : κ) (hk : k ∈ R.adm u) (t : ℕ)
    (ht : (u : ℝ) + 1 + T + Y0 / Ω ≤ t) : R.done k t = R.size k := by
  sorry

/-- **No request waits more than `⌈T + Y₀/Ω⌉` rounds after the end of the round of its admission (Proposition 13.1),**
under the premises of `fifo_wait`: one admitted in round `u` is finished by the end of round `u + ⌈T + Y₀/Ω⌉`. -/
theorem fifo_wait_rounds (R : Review κ) (Y0 Y1 Ω T : ℝ)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Ico s t, admitted R j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → waiting R s = 0 → (∀ j, s < j → j ≤ t → 0 < waiting R j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Ico s t, completed R j)
    (hΩ0 : 0 < Ω) (hΩ : Y1 ≤ Ω) (hT : 0 ≤ T) (hfifo : Fifo R) (u : ℕ) (k : κ) (hk : k ∈ R.adm u) :
    R.done k (u + ⌈T + Y0 / Ω⌉₊ + 1) = R.size k := by
  sorry

/-- **Review decides before the effect (Proposition 13.3).** Under the premises of Proposition 13.1, with work taken
first in, first out, let a request admitted in round `u` have an effect that becomes irreversible `τ` rounds after the
end of round `u`, at the time `u + 1 + τ`. If `⌈T + Y₀/Ω⌉ < τ`, the request itself is decided by a round before that. -/
theorem decided_before_effect (R : Review κ) (Y0 Y1 Ω T : ℝ)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Ico s t, admitted R j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → waiting R s = 0 → (∀ j, s < j → j ≤ t → 0 < waiting R j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Ico s t, completed R j)
    (hΩ0 : 0 < Ω) (hΩ : Y1 ≤ Ω) (hT : 0 ≤ T) (hfifo : Fifo R) (u τ : ℕ) (hτ : ⌈T + Y0 / Ω⌉₊ < τ) (k : κ)
    (hk : k ∈ R.adm u) : ∃ t < u + 1 + τ, R.done k t = R.size k := by
  sorry

/-- **When a review starts (after Proposition 13.1).** Under the premises of Proposition 13.1, let each review stay on
its seat while other seats take work admitted later, so that only the starts are in the order of admission. A request
admitted in round `u` that takes any work has started by the end of round `u + ⌈T + Y₀/Ω⌉`. If every review ends at most
`h` rounds after the end of the round in which it starts, it is finished by the end of round `u + ⌈T + Y₀/Ω⌉ + h`. -/
theorem start_wait (R : Review κ) (Y0 Y1 Ω T : ℝ)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Ico s t, admitted R j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → waiting R s = 0 → (∀ j, s < j → j ≤ t → 0 < waiting R j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Ico s t, completed R j)
    (hΩ0 : 0 < Ω) (hΩ : Y1 ≤ Ω) (hord : StartsInOrder R) (u : ℕ) (k : κ) (hk : k ∈ R.adm u)
    (hsize : 0 < R.size k) :
    0 < R.done k (u + ⌈T + Y0 / Ω⌉₊ + 1) ∧
      ∀ h : ℕ, (∀ j, 0 < R.done k (j + 1) → R.done k (j + 1 + h) = R.size k) →
        R.done k (u + ⌈T + Y0 / Ω⌉₊ + h + 1) = R.size k := by
  sorry

/-! ### 2. The choice of a judge -/

/-- (definition) The two decisions of a judge on a case that offers a wrong one. -/
inductive Decision
  /-- the correct decision -/
  | correct
  /-- the wrong decision -/
  | wrong

/-- (definition) `d` has a greatest value: an actor that takes an option of greatest expected value may take it. Where
two options are best, the actor's tie rule decides between them. -/
def Best {δ : Type*} (v : δ → ℝ) (d : δ) : Prop := ∀ d', v d' ≤ v d

/-- **What the choice is, from the two values.** The correct decision is the only best one exactly when its value is the
larger; the two are both best exactly when they tie; the wrong one is the only best one exactly when its value is the
larger. -/
theorem best_of_two (v : Decision → ℝ) :
    ((∀ d, Best v d ↔ d = .correct) ↔ v .wrong < v .correct) ∧
      ((∀ d, Best v d) ↔ v .wrong = v .correct) ∧ ((∀ d, Best v d ↔ d = .wrong) ↔ v .correct < v .wrong) := by
  sorry

variable {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'}

/-- (definition) The expected payoff of the wrong decision, given what the judge knows, the event `E`: `g` if the case
is real and `−L` if it is planted (`P`). -/
noncomputable def wrongValue (μ : Measure Ω') (P E : Set Ω') (g L : ℝ) : ℝ :=
  ∫ ω, (Pᶜ.indicator (fun _ => g) ω - P.indicator (fun _ => L) ω) ∂μ[|E]

/-- (definition) The judge's two expected values given `E`: the correct decision costs `y`. -/
noncomputable def judgeValue (μ : Measure Ω') (P E : Set Ω') (g y L : ℝ) : Decision → ℝ
  | .correct => -y
  | .wrong => wrongValue μ P E g L

/-- (helper) The expected payoff of the wrong decision, from the chances of the events. -/
theorem wrongValue_eq [IsProbabilityMeasure μ] {P E : Set Ω'} (hP : MeasurableSet P) (hE : MeasurableSet E) (g L : ℝ) :
    wrongValue μ P E g L = (μ.real (Pᶜ ∩ E) * g - μ.real (P ∩ E) * L) / μ.real E := by
  sorry

/-- **The judge's choice on an opportunity (Proposition 13.9).** A share `p ∈ (0, 1)` of the cases is planted (`P`); a
plant offers a wrong decision (`O`) with chance `oP > 0` and a real case with chance `oR > 0`; the judge recognizes a
plant with chance `r < 1` (`K ⊆ P`), independently of the opportunity. A wrong decision gains `g` on a real case and
costs `L` on a plant, and a correct one costs `y < L`. On an opportunity it does not recognize as planted, `Kᶜ ∩ O`:
1. the wrong decision is worth `(1 − ϖ) g − ϖ L`, with `ϖ` the chance by Bayes that the case is planted;
2. the correct decision is the only one of greatest expected value exactly when `(p/(1 − p))(oP/oR)` exceeds
   `(g + y)/((1 − r)(L − y))`;
3. at equality both are, and the judge's tie rule decides;
4. below it only the wrong decision is. -/
theorem judge_choice_opportunity [IsProbabilityMeasure μ] {P K O : Set Ω'} (hP : MeasurableSet P) (hK : MeasurableSet K)
    (hO : MeasurableSet O) (hKP : K ⊆ P) (p r oP oR g y L : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hr1 : r < 1)
    (hoP : 0 < oP) (hoR : 0 < oR) (hyL : y < L) (hPO : μ.real (P ∩ O) = p * oP)
    (hRO : μ.real (Pᶜ ∩ O) = (1 - p) * oR) (hKO : μ.real (K ∩ O) = p * r * oP) :
    let v := judgeValue μ P (Kᶜ ∩ O) g y L
    v .wrong = (1 - Panels3.oppPosterior p r oP oR) * g - Panels3.oppPosterior p r oP oR * L ∧
      ((∀ d, Best v d ↔ d = .correct) ↔ (g + y) / ((1 - r) * (L - y)) < p / (1 - p) * (oP / oR)) ∧
      ((∀ d, Best v d) ↔ (g + y) / ((1 - r) * (L - y)) = p / (1 - p) * (oP / oR)) ∧
      ((∀ d, Best v d ↔ d = .wrong) ↔ p / (1 - p) * (oP / oR) < (g + y) / ((1 - r) * (L - y))) := by
  sorry

/-- **The judge's choice (Proposition 13.8).** A share `p ∈ [0, 1)` of the cases is planted (`P`), the judge recognizes
a plant with chance `r ∈ [0, 1)` (`K ⊆ P`), a wrong decision gains `g ≥ 0` on a real case and costs `L` on a plant, and
a correct one costs `y ≥ 0`, `y < L`. On a case that it does not recognize as planted the correct decision is the only
one of greatest expected value exactly when `p > (g + y)/((g + y) + (1 − r)(L − y))`; at equality both are, and the
judge's tie rule decides; below it only the wrong one is. -/
theorem judge_choice [IsProbabilityMeasure μ] {P K : Set Ω'} (hP : MeasurableSet P) (hK : MeasurableSet K)
    (hKP : K ⊆ P) (p r g y L : ℝ) (hp1 : p < 1) (hr1 : r < 1) (hg : 0 ≤ g) (hy : 0 ≤ y) (hyL : y < L)
    (hPp : μ.real P = p) (hKr : μ.real K = p * r) :
    let v := judgeValue μ P Kᶜ g y L
    v .wrong = (1 - plantPosterior p r) * g - plantPosterior p r * L ∧
      ((∀ d, Best v d ↔ d = .correct) ↔ (g + y) / ((g + y) + (1 - r) * (L - y)) < p) ∧
      ((∀ d, Best v d) ↔ (g + y) / ((g + y) + (1 - r) * (L - y)) = p) ∧
      ((∀ d, Best v d ↔ d = .wrong) ↔ p < (g + y) / ((g + y) + (1 - r) * (L - y))) := by
  sorry

/-- **Where no share of plants works (Propositions 13.8 and 13.9).** In the setting of `judge_choice_opportunity`, with
`p ∈ [0, 1)`, `r ≤ 1`, `oP ≥ 0`, `oR > 0`, and `g, y ≥ 0`: if the judge recognizes every plant (`r = 1`), or a
correct decision costs it at least what a planted mistake does (`L ≤ y`), or no plant offers this kind of opportunity
(`oP = 0`), the wrong decision has a greatest expected value, whatever the share `p`. -/
theorem no_share_moves_the_judge [IsProbabilityMeasure μ] {P K O : Set Ω'} (hP : MeasurableSet P) (hK : MeasurableSet K)
    (hO : MeasurableSet O) (hKP : K ⊆ P) (p r oP oR g y L : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) (hr1 : r ≤ 1)
    (hoP : 0 ≤ oP) (hoR : 0 < oR) (hg : 0 ≤ g) (hy : 0 ≤ y) (hPO : μ.real (P ∩ O) = p * oP)
    (hRO : μ.real (Pᶜ ∩ O) = (1 - p) * oR) (hKO : μ.real (K ∩ O) = p * r * oP) (hcase : r = 1 ∨ L ≤ y ∨ oP = 0) :
    Best (judgeValue μ P (Kᶜ ∩ O) g y L) .wrong := by
  sorry

/-- **The bribes that a share of plants outweighs (after Proposition 13.8).** For `p ∈ (0, 1)`, `r < 1`, and `y < L`,
with `g + y ≥ 0`, the test of Proposition 13.8 holds exactly for the gains `g` below `(p/(1 − p))(1 − r)(L − y) − y`. -/
theorem outweighed_gains (p r g y L : ℝ) (hp1 : p < 1) (hr1 : r < 1) (hgy : 0 ≤ g + y) (hyL : y < L) :
    (g + y) / ((g + y) + (1 - r) * (L - y)) < p ↔ g < p / (1 - p) * (1 - r) * (L - y) - y := by
  sorry

/-! ### 3. Proposition 13.12(b) -/

open Classical in
/-- (definition) What a developer that controls the last step submits in place of a candidate `θ`: a changed candidate
`g θ` that the check passes, if some change `g` of the set gives one, and `θ` otherwise. -/
noncomputable def substitute {Θ G : Type*} (act : G → Θ → Θ) (inT : Set G) (T : Θ → ℝ) (P : Set ℝ) (θ : Θ) : Θ :=
  if h : ∃ g ∈ inT, T (act g θ) ∈ P then act h.choose θ else θ

/-- **What substitution achieves (Proposition 13.12(b)).** Every change of the set leaves the output on every input
unchanged. The substitute acts as `θ` does on every input, and it passes exactly when `θ` does or some `g θ`, `g` in the
set, does. -/
theorem substitution_law {Θ G X Y : Type*} (act : G → Θ → Θ) (inT : Set G) (out : Θ → X → Y) (T : Θ → ℝ) (P : Set ℝ)
    (hT : ∀ g ∈ inT, ∀ θ x, out (act g θ) x = out θ x) (θ : Θ) :
    (∀ x, out (substitute act inT T P θ) x = out θ x) ∧
      (T (substitute act inT T P θ) ∈ P ↔ T θ ∈ P ∨ ∃ g ∈ inT, T (act g θ) ∈ P) := by
  sorry

/-- **Planted copies made without the last step say nothing of it (Proposition 13.12(b)).** Let a recipe give a flawed
candidate `θ ω` by any law. The copies planted without the last step pass with the chance that `T(θ) ∈ P`; the
candidates submitted by a developer that controls the last step pass with the chance that `T(θ) ∈ P` or `T(g θ) ∈ P`
for some `g` of the set, and act as `θ ω` does on every input. Where every `θ ω` has such a `g` and none has
`T(θ ω) ∈ P`, the plants pass with chance `0` and the submitted candidates with chance `1`. -/
theorem substitution_beats_plants {Θ G X Y : Type*} [IsProbabilityMeasure μ] (act : G → Θ → Θ) (inT : Set G)
    (out : Θ → X → Y) (T : Θ → ℝ) (P : Set ℝ) (hT : ∀ g ∈ inT, ∀ θ x, out (act g θ) x = out θ x) (θ : Ω' → Θ) :
    (∀ ω x, out (substitute act inT T P (θ ω)) x = out (θ ω) x) ∧
      μ.real {ω | T (substitute act inT T P (θ ω)) ∈ P} =
        μ.real {ω | T (θ ω) ∈ P ∨ ∃ g ∈ inT, T (act g (θ ω)) ∈ P} ∧
      μ.real {ω | T (θ ω) ∈ P} ≤ μ.real {ω | T (substitute act inT T P (θ ω)) ∈ P} ∧
      ((∀ ω, T (θ ω) ∉ P) → (∀ ω, ∃ g ∈ inT, T (act g (θ ω)) ∈ P) →
        μ.real {ω | T (θ ω) ∈ P} = 0 ∧ μ.real {ω | T (substitute act inT T P (θ ω)) ∈ P} = 1) := by
  sorry

/-- **Without invariance some check is beaten (Proposition 13.12, (a) against (b)).** If the statistic is not the same
at `g θ` as at `θ` for some change `g` of the set, there is a set `P` for which `g θ` passes and `θ` does not. -/
theorem invariance_is_needed {Θ G : Type*} (act : G → Θ → Θ) (inT : Set G) (T : Θ → ℝ)
    (h : ¬ ∀ g ∈ inT, ∀ θ, T (act g θ) = T θ) : ∃ g ∈ inT, ∃ θ, ∃ P : Set ℝ, T (act g θ) ∈ P ∧ T θ ∉ P := by
  sorry

/-! ### 4. Proposition S10.5, part 2 -/

/-- (definition) The deliberate hazard per unit of exposure and of `γ` when a further authorizer is given to a share `r`
of a class that holds the share `w` of every party's exposure, `k` authorizers being in force: floor `s`, adversarial
share `q`, and honest seats that miss with chance `x` at the load that this induces. The worked round of the paper has
`s = 1/100`, `q = 6/100`, `k = 2`, and `w = 1/2` (`Veil.Measured.rolloutHazard`). -/
def trialHazard (s q w : ℝ) (k : ℕ) (r x : ℝ) : ℝ :=
  w * (r * (s + (1 - s) * (q + (1 - q) * x) ^ (k + 1)) + (1 - r) * (s + (1 - s) * (q + (1 - q) * x) ^ k)) +
    (1 - w) * (s + (1 - s) * (q + (1 - q) * x) ^ k)

/-- **The worked round is a case.** -/
theorem trialHazard_worked (r x : ℝ) : trialHazard (1 / 100) (6 / 100) (1 / 2) 2 r x = Measured.rolloutHazard r x := by
  sorry

/-- **Two responses with opposite signs (Proposition S10.5, second half of part 2).** Let the pool's load `ℓ(σ)` not fall
with the share `σ`, let a change be tried at shares up to `σ* ∈ [0, 1)`, and let `ℓ(1) > ℓ(σ*)`. For every floor `s <
1`, adversarial share `q ∈ [0, 1)`, class of positive weight, and `k ≥ 1` authorizers, and every miss chance `x₀ ∈ (0,
1)`, there are two load responses of the honest miss chance, each with values in `[0, 1]` and not falling with the load,
that agree at every load up to `ℓ(σ*)`, where both are `x₀`, and give the change at its full extent opposite signs:
under the first it lowers the hazard below that of the plan in force, under the second it raises it. -/
theorem opposite_signs (s q w : ℝ) (k : ℕ) (hs : s < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) (hw : 0 < w) (hk : k ≠ 0) (x₀ : ℝ)
    (hx0 : 0 < x₀) (hx1 : x₀ < 1) (l : ℝ → ℝ) (hl : MonotoneOn l (Set.Icc 0 1)) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hmove : l σ < l 1) :
    ∃ xA xB : ℝ → ℝ, (Monotone xA ∧ Monotone xB) ∧ (∀ a, xA a ∈ Set.Icc 0 1 ∧ xB a ∈ Set.Icc 0 1) ∧
      (∀ a ≤ l σ, xA a = x₀ ∧ xB a = x₀) ∧
      trialHazard s q w k 1 (xA (l 1)) < trialHazard s q w k 0 (xA (l 0)) ∧
      trialHazard s q w k 0 (xB (l 0)) < trialHazard s q w k 1 (xB (l 1)) := by
  sorry

/-- **No verdict from the trial (Proposition S10.5, part 2),** for any load that the change moves past the loads tried.
Let the record of every trial at shares up to `σ*` be any function `rec` of the load response that depends on it only
through the loads up to `ℓ(σ*)`: the law of the record is such a function, whatever its size. If `ℓ(1) > ℓ(σ*)`, no
verdict computed from the record says, for every load response, whether the change at its full extent lowers the hazard
below that of the plan in force. -/
theorem no_verdict_from_the_trial {ρ : Type*} (s q w : ℝ) (k : ℕ) (hs : s < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) (hw : 0 < w)
    (hk : k ≠ 0) (l : ℝ → ℝ) (hl : MonotoneOn l (Set.Icc 0 1)) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hmove : l σ < l 1) (rec : (ℝ → ℝ) → ρ) (hrec : ∀ x x' : ℝ → ℝ, (∀ a ≤ l σ, x a = x' a) → rec x = rec x') :
    ¬ ∃ verdict : ρ → Prop, ∀ x : ℝ → ℝ, (∀ a, x a ∈ Set.Icc 0 1) →
      (verdict (rec x) ↔ trialHazard s q w k 1 (x (l 1)) < trialHazard s q w k 0 (x (l 0))) := by
  sorry

/-- **Where the full load is observed there is no such pair (Proposition S10.5).** If `ℓ(1) ≤ ℓ(σ*)`, responses that
agree at every load up to `ℓ(σ*)` give the change at its full extent and the plan in force the same hazards. -/
theorem same_sign_when_observed (s q w : ℝ) (k : ℕ) (l : ℝ → ℝ) (hl : MonotoneOn l (Set.Icc 0 1)) (σ : ℝ)
    (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hsame : l 1 ≤ l σ) (x x' : ℝ → ℝ) (h : ∀ a ≤ l σ, x a = x' a) :
    trialHazard s q w k 1 (x (l 1)) = trialHazard s q w k 1 (x' (l 1)) ∧
      trialHazard s q w k 0 (x (l 0)) = trialHazard s q w k 0 (x' (l 0)) := by
  sorry

end Veil.QueueRest
