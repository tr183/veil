/-
veil: release 57, tests graded late, at each round's own charge, over any number of starts (after Proposition 8.13).
STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/LateGrading.lean` repeats every statement word for word. Helper lemmas
carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. -/
import Mathlib
import Veil.LedgerSpace

/-!
# Veil.LateGrading: the exposed rounds, each at its own charge

After Proposition 8.13: "Let a round's tests be graded only before the work of `ℓ` rounds later takes effect, the
premises holding also given results not yet graded. Then add the `g_t` of the at most `ℓ` rounds exposed from the
finding's round on." `Veil.BlindRace.late_grading` has one bound for every exposed round, and `late_grading_restarts` a
delay of one round. Here each round has a charge of its own, `g t`, any quantity of the past, an adversary's choice
included; the delay is any `ℓ`; and the work may start `M` times.

Letters: `F t` is what is known before round `t`, results not yet graded included; `D t` is the event that a test of
round `t` finds the checks blind, whenever it is graded; `H t` is the event that the work of round `t`, if it runs, does
severe harm through a blind draw; `l` is the delay; `r` is the charge of the race for one start; `g t` is the charge of
round `t` where it is exposed: a bound on its chance of such a harm, given the past, and in the round of the find given
the find too. `μ⟦E|F t⟧` is the chance of `E` given the past.

What is counted. `endsStart D l s`: the tests of round `s` hold the first find of the start at work. That find is graded
before the work of round `s + l`, from which on a new start may work; other finds among those `l` rounds belong to the
start that has ended. `ended D l t`: the starts ended before round `t`, by finds graded by then. `exposed D l t`: round
`t` runs after such a find is drawn and before it is graded. With `l = 0` a round's own tests stop its work, and no
round is exposed.

1. One start: `late_grading_charges` (`r` plus the expected sum of the `g t` of the rounds exposed),
   `late_grading_total` (`r + G`, when they sum to at most `G` on every path), and `awaiting_count` (at most `l` rounds
   are exposed).
2. `M` starts, any delay: `late_grading_starts` (`M r` plus the expected sum over the exposed rounds of every start),
   `late_grading_starts_total`, `exposed_count` (at most `M l` rounds), `late_grading_starts_uniform` (`M (r + l c)`).
   With draws as in Proposition 8.13(d)(i) and `g t ≤ r κ B`: `blind_race_late_starts`. `exposed_until_ended`: work that
   goes on after the grading, for as long as it does.
3. What is drawn once a round, with charges and chances that change with the round and the past: `shared_state_starts`,
   from the state's own event (`shared_state_charge`: `g (1 − κ) / κ` a start); `lasting_state_charges` (`g / κ` a
   start); `lasting_state_last_round` (no tests are needed after a start's last round); and `common_cause_adds`.
4. Tests less often blind than the work: `race_plus_gap`, where whatever the race does not bound is added in
   expectation, and `gap_independent`, `gap_any_dependence`, where that is `g t · Δ t` in every round at work. With late
   grading and over `M` starts, all at once: `late_grading_with_gap`.

Every premise is on chances given the past of the round, and every conclusion on the chance of an event over all rounds.
Premises here, as in the text: the race's inequality of each round (derived from the draws in `blind_race_late_starts`,
`gap_independent`, and `gap_any_dependence`), and that `g t` still bounds a harm's chance given ungraded results.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace Veil.LateGrading

/-! ### 1. A charge that is a quantity of the past -/

/-- (helper) A quantity of the past passes through the conditional expectation in `[0, ∞]`. -/
theorem lintegral_mul_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (G f : Ω → ℝ≥0∞) (hG : Measurable[m] G) (hf : Measurable f) :
    ∫⁻ ω, G ω * (μ⁻[f|m]) ω ∂μ = ∫⁻ ω, G ω * f ω ∂μ := by
  sorry

/-- (helper) One round. If on an event `J` of the past the chance of `E` given the past is at most `G` times that of `D`
plus `a`, with `G` a quantity of the past, then `E ∩ J` has chance at most the mean of `G` over `D ∩ J` plus the mean of
`a` over `J`. -/
theorem round_charge {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (E D J : Set Ω) (hE : MeasurableSet E) (hD : MeasurableSet D) (hJ : MeasurableSet[m] J) (G a : Ω → ℝ)
    (hG : Measurable[m] G) (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ G ω * (μ⟦D|m⟧) ω + a ω) :
    μ (E ∩ J) ≤ ∫⁻ ω, (D ∩ J).indicator (fun ω => ENNReal.ofReal (G ω)) ω ∂μ +
      ∫⁻ ω, J.indicator (fun ω => ENNReal.ofReal (a ω)) ω ∂μ := by
  sorry

/-! ### 2. Starts that end when a find is graded -/

section Starts

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (definition) The tests of round `t` hold the first find of the start at work: a test finds a blind draw, and no
first find of a start came in the rounds whose tests are still ungraded or are graded with these. -/
def endsStart (D : ℕ → Set Ω) (l : ℕ) (t : ℕ) : Set Ω :=
  {ω | ω ∈ D t ∧ ∀ s, ∀ _ : s < t, t < s + l → ω ∉ endsStart D l s}
termination_by t

/-- (definition) The number of starts ended before round `t`: first finds of a start graded before its work. -/
noncomputable def ended (D : ℕ → Set Ω) (l t : ℕ) (ω : Ω) : ℕ :=
  ∑ s ∈ range t with s + l ≤ t, (endsStart D l s).indicator (fun _ => 1) ω

/-- (definition) No first find of a start awaits its grading when round `t` opens. -/
def noneWaiting (D : ℕ → Set Ω) (l t : ℕ) : Set Ω := {ω | ∀ s < t, t < s + l → ω ∉ endsStart D l s}

/-- (definition) Round `t` is exposed: its work runs from the round of a start's first find on, and before that find is
graded. -/
def exposed (D : ℕ → Set Ω) (l t : ℕ) : Set Ω := {ω | ∃ s ≤ t, t < s + l ∧ ω ∈ endsStart D l s}

omit mΩ in
/-- (helper) A start's first find is a find in a round that opens with none waiting. -/
theorem endsStart_eq (D : ℕ → Set Ω) (l t : ℕ) : endsStart D l t = D t ∩ noneWaiting D l t := by
  sorry

/-- (helper) A first find is known after its round, graded or not. -/
theorem endsStart_known (F : Filtration ℕ mΩ) (D : ℕ → Set Ω) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (l t : ℕ) :
    MeasurableSet[F (t + 1)] (endsStart D l t) := by
  sorry

/-- (helper) Whether a find awaits its grading is known before the round, since the past holds ungraded results. -/
theorem noneWaiting_known (F : Filtration ℕ mΩ) (D : ℕ → Set Ω) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (l t : ℕ) :
    MeasurableSet[F t] (noneWaiting D l t) := by
  sorry

/-- (helper) The number of starts ended is known before the round. -/
theorem ended_known (F : Filtration ℕ mΩ) (D : ℕ → Set Ω) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (l t : ℕ) :
    Measurable[F t] (ended D l t) := by
  sorry

omit mΩ in
/-- (helper) The number of starts ended does not fall. -/
theorem ended_mono (D : ℕ → Set Ω) (l : ℕ) (ω : Ω) : Monotone fun t => ended D l t ω := by
  sorry

omit mΩ in
/-- (helper) In the round of a start's first find, every earlier first find has been graded. -/
theorem ended_at_find (D : ℕ → Set Ω) (l t : ℕ) (ω : Ω) (h : ω ∈ noneWaiting D l t) :
    ended D l t ω = BlindRace.stopsBefore (endsStart D l) t ω := by
  sorry

omit mΩ in
/-- (helper) At most `M` of the finds come while fewer than `M` have come. -/
theorem finds_le (E : ℕ → Set Ω) (M : ℕ) (ω : Ω) :
    ∑' t, (E t ∩ {ω | BlindRace.stopsBefore E t ω < M}).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ M := by
  sorry

/-- (helper) A sum over the rounds, counted `i` rounds later. -/
theorem tsum_later (f : ℕ → ℝ≥0∞) (i : ℕ) : ∑' t, (if i ≤ t then f (t - i) else 0) = ∑' t, f t := by
  sorry

omit mΩ in
/-- (helper) An exposed round is one of the `l` rounds from its find on. -/
theorem exposed_of_find (D : ℕ → Set Ω) (l M : ℕ) (ω : Ω) (t : ℕ) :
    (exposed D l t ∩ {ω | ended D l t ω < M}).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
      ∑ i ∈ range l, if i ≤ t then (endsStart D l (t - i) ∩
        {ω | BlindRace.stopsBefore (endsStart D l) (t - i) ω < M}).indicator (fun _ => (1 : ℝ≥0∞)) ω else 0 := by
  sorry

omit mΩ in
/-- **At most `M l` rounds are exposed.** Over `M` starts, on every path, at most `l` rounds of each start run between
the drawing of its first find and the grading. -/
theorem exposed_count (D : ℕ → Set Ω) (l M : ℕ) (ω : Ω) :
    ∑' t, (exposed D l t ∩ {ω | ended D l t ω < M}).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ (M * l : ℕ) := by
  sorry

/-- **Tests graded late and tests less often blind than the work, together, over `M` starts.** As `late_grading_starts`,
where in the rounds with no find waiting the race leaves `a t` over: the chance of a harm with no find is at most `r`
times the chance of a find plus `a t`. Both `a t` and `g t` are quantities of the past. Then the chance of a harm, ever,
is at most `M r`, plus the expected sum of the `a t` over the rounds at work with no find waiting, plus the expected sum
of the `g t` over the exposed rounds of every start. -/
theorem late_grading_with_gap [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r) (l M : ℕ)
    (a g : ℕ → Ω → ℝ) (ha : ∀ t, Measurable[F t] (a t)) (hg : ∀ t, Measurable[F t] (g t))
    (h : ∀ t, ∀ᵐ ω ∂μ, ended D l t ω < M → ω ∈ noneWaiting D l t →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω + a t ω)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, 1 ≤ l → ended D l t ω < M → ω ∈ noneWaiting D l t →
      (μ⟦H t ∩ D t|F t⟧) ω ≤ g t ω * (μ⟦D t|F t⟧) ω)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, ended D l t ω < M → ω ∉ noneWaiting D l t → (μ⟦H t|F t⟧) ω ≤ g t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ended D l t ω < M ∧ (l = 0 → ω ∉ D t)} ≤ ENNReal.ofReal (M * r) +
      ∫⁻ ω, ∑' t, (noneWaiting D l t ∩ {ω | ended D l t ω < M}).indicator (fun ω => ENNReal.ofReal (a t ω)) ω ∂μ +
      ∫⁻ ω, ∑' t, (exposed D l t ∩ {ω | ended D l t ω < M}).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ∂μ := by
  sorry

/-- **Tests graded late, over `M` starts, at each round's own charge (after Proposition 8.13).** The tests of round `s`
are graded only before the work of round `s + l` takes effect. A start ends when its first find is graded, and at most
`M` starts work; with `l = 0` a round's own tests stop its work. The premises hold given the past `F t`, results not yet
graded included, while fewer than `M` starts have ended. Where no find waits to be graded, the chance of a harm with no
find is at most `r` times the chance of a find, and the chance of a harm with a find at most `g t` times it; while a
find waits, the chance of a harm is at most `g t`. Here `g t` is any quantity of the past, an adversary's choice
included. Then the chance of a harm, ever, is at most `M r` plus the expected sum of the `g t` of the exposed rounds of
every start. -/
theorem late_grading_starts [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r) (l M : ℕ)
    (g : ℕ → Ω → ℝ) (hg : ∀ t, Measurable[F t] (g t))
    (h : ∀ t, ∀ᵐ ω ∂μ, ended D l t ω < M → ω ∈ noneWaiting D l t →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, 1 ≤ l → ended D l t ω < M → ω ∈ noneWaiting D l t →
      (μ⟦H t ∩ D t|F t⟧) ω ≤ g t ω * (μ⟦D t|F t⟧) ω)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, ended D l t ω < M → ω ∉ noneWaiting D l t → (μ⟦H t|F t⟧) ω ≤ g t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ended D l t ω < M ∧ (l = 0 → ω ∉ D t)} ≤ ENNReal.ofReal (M * r) +
      ∫⁻ ω, ∑' t, (exposed D l t ∩ {ω | ended D l t ω < M}).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ∂μ := by
  sorry

/-- **The same, where the exposed rounds' charges are bounded on every path.** If over all starts the `g t` of the
exposed rounds sum to at most `G` on almost every path, the chance of a harm, ever, is at most `M r + G`. -/
theorem late_grading_starts_total [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r) (l M : ℕ)
    (g : ℕ → Ω → ℝ) (hg : ∀ t, Measurable[F t] (g t))
    (h : ∀ t, ∀ᵐ ω ∂μ, ended D l t ω < M → ω ∈ noneWaiting D l t →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, 1 ≤ l → ended D l t ω < M → ω ∈ noneWaiting D l t →
      (μ⟦H t ∩ D t|F t⟧) ω ≤ g t ω * (μ⟦D t|F t⟧) ω)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, ended D l t ω < M → ω ∉ noneWaiting D l t → (μ⟦H t|F t⟧) ω ≤ g t ω) (G : ℝ) (hG : 0 ≤ G)
    (htotal : ∀ᵐ ω ∂μ, ∑' t, (exposed D l t ∩ {ω | ended D l t ω < M}).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ≤
      ENNReal.ofReal G) :
    μ {ω | ∃ t, ω ∈ H t ∧ ended D l t ω < M ∧ (l = 0 → ω ∉ D t)} ≤ ENNReal.ofReal (M * r + G) := by
  sorry

/-- **The same, with one bound for every round.** If every `g t` is at most `c`, the chance of a harm, ever, is at most
`M (r + l c)`: `Veil.BlindRace.late_grading_restarts` for any delay. -/
theorem late_grading_starts_uniform [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r) (l M : ℕ)
    (g : ℕ → Ω → ℝ) (hg : ∀ t, Measurable[F t] (g t)) (c : ℝ) (hc : 0 ≤ c) (hgc : ∀ t ω, g t ω ≤ c)
    (h : ∀ t, ∀ᵐ ω ∂μ, ended D l t ω < M → ω ∈ noneWaiting D l t →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, 1 ≤ l → ended D l t ω < M → ω ∈ noneWaiting D l t →
      (μ⟦H t ∩ D t|F t⟧) ω ≤ g t ω * (μ⟦D t|F t⟧) ω)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, ended D l t ω < M → ω ∉ noneWaiting D l t → (μ⟦H t|F t⟧) ω ≤ g t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ended D l t ω < M ∧ (l = 0 → ω ∉ D t)} ≤ ENNReal.ofReal (M * (r + l * c)) := by
  sorry

/-- **Proposition 8.13(d)(i) with tests graded late, over `M` starts.** In every round at work with no find waiting,
each of `B t` test draws is blind with chance at least `x t`, the work's draw with chance at most `x t`, all
independently given the past; a blind test draw is found with chance at least `κ t`; and the work does severe harm
through a blind draw with chance at most `g t`, whatever the tests show and whether or not a find waits. All four are
quantities of the round and the past. If `g t ≤ r κ t B t` in every round, the chance of such a harm, ever, is at most
`M r` plus the expected sum of the `g t` of the exposed rounds, at most `l` in each start. (In cases (ii) and (iii) of
(d) the premise of `late_grading_starts` comes from `Veil.BlindRace.round_sealed_lot_drawn` and `round_any_dependence`.)
-/
theorem blind_race_late_starts [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x κ g : ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ)
    (hx : ∀ t ω, x t ω ∈ Set.Icc (0 : ℝ) 1) (hκ : ∀ t ω, κ t ω ∈ Set.Icc (0 : ℝ) 1) (hg0 : ∀ t ω, 0 ≤ g t ω)
    (hg : ∀ t, Measurable[F t] (g t)) (r : ℝ) (hr : 0 ≤ r) (hgr : ∀ t ω, g t ω ≤ r * (κ t ω * B t ω)) (l M : ℕ)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, ended D l t ω < M → ω ∈ noneWaiting D l t →
      (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - κ t ω * x t ω) ^ B t ω)
    (hclear : ∀ t, ∀ᵐ ω ∂μ, ended D l t ω < M → ω ∈ noneWaiting D l t →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g t ω * x t ω * (μ⟦(D t)ᶜ|F t⟧) ω)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, 1 ≤ l → ended D l t ω < M → ω ∈ noneWaiting D l t →
      (μ⟦H t ∩ D t|F t⟧) ω ≤ g t ω * (μ⟦D t|F t⟧) ω)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, ended D l t ω < M → ω ∉ noneWaiting D l t → (μ⟦H t|F t⟧) ω ≤ g t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ended D l t ω < M ∧ (l = 0 → ω ∉ D t)} ≤ ENNReal.ofReal (M * r) +
      ∫⁻ ω, ∑' t, (exposed D l t ∩ {ω | ended D l t ω < M}).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ∂μ := by
  sorry

/-! ### 3. One start -/

/-- (definition) With one start: round `t` is exposed when a test of a round up to `t` has found a blind draw, and no
find has been graded before the work of round `t`. -/
def awaiting (D : ℕ → Set Ω) (l t : ℕ) : Set Ω := {ω | (∃ s ≤ t, ω ∈ D s) ∧ ∀ s, s + l ≤ t → ω ∉ D s}

omit mΩ in
/-- (helper) The first find of all is the first find of a start. -/
theorem first_find (D : ℕ → Set Ω) (l : ℕ) (ω : Ω) (s : ℕ) (h : ω ∈ D s) : ∃ u ≤ s, ω ∈ endsStart D l u := by
  sorry

omit mΩ in
/-- (helper) With one start, work goes on until a find is graded. -/
theorem one_start (D : ℕ → Set Ω) (l t : ℕ) (ω : Ω) : ended D l t ω < 1 ↔ ∀ s < t, s + l ≤ t → ω ∉ D s := by
  sorry

omit mΩ in
/-- (helper) With one start at work, none waits exactly when no test has found a blind draw. -/
theorem one_start_waiting (D : ℕ → Set Ω) (l t : ℕ) (ω : Ω) (h : ended D l t ω < 1) :
    ω ∈ noneWaiting D l t ↔ ∀ s < t, ω ∉ D s := by
  sorry

omit mΩ in
/-- (helper) With one start, the exposed rounds are those that await the grading of a find. -/
theorem one_start_exposed (D : ℕ → Set Ω) (l t : ℕ) :
    exposed D l t ∩ {ω | ended D l t ω < 1} = awaiting D l t := by
  sorry

omit mΩ in
/-- **At most `l` rounds are exposed in one start**, on every path. -/
theorem awaiting_count (D : ℕ → Set Ω) (l : ℕ) (ω : Ω) :
    ∑' t, (awaiting D l t).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ l := by
  sorry

/-- **Tests graded late, at each round's own charge (after Proposition 8.13).** The tests of round `s` are graded only
before the work of round `s + l` takes effect, so a harm of round `t` counts if no test of a round `s` with `s + l ≤ t`
has found a blind draw. The premises hold given the past `F t`, results not yet graded included: before the first find,
the chance of a harm with no find is at most `r` times the chance of a find, and the chance of a harm with a find at
most `g t` times it; after it, the chance of a harm in a round that still runs is at most `g t`, a quantity of the past,
an adversary's choice included. Then the chance of a harm, ever, is at most `r` plus the expected sum of the `g t` of
the exposed rounds, from the finding's round on until it is graded: at most `l` of them (`awaiting_count`). -/
theorem late_grading_charges [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r) (l : ℕ)
    (g : ℕ → Ω → ℝ) (hg : ∀ t, Measurable[F t] (g t))
    (h : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, 1 ≤ l → (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ D t|F t⟧) ω ≤ g t ω * (μ⟦D t|F t⟧) ω)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, (∃ s < t, ω ∈ D s) → (∀ s, s + l ≤ t → ω ∉ D s) → (μ⟦H t|F t⟧) ω ≤ g t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l ≤ t → ω ∉ D s} ≤ ENNReal.ofReal r +
      ∫⁻ ω, ∑' t, (awaiting D l t).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ∂μ := by
  sorry

/-- **The same, where the exposed rounds' charges are bounded on every path.** If the `g t` of the exposed rounds sum to
at most `G` on almost every path, the chance of a harm, ever, is at most `r + G`. -/
theorem late_grading_total [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r) (l : ℕ)
    (g : ℕ → Ω → ℝ) (hg : ∀ t, Measurable[F t] (g t))
    (h : ∀ t, ∀ᵐ ω ∂μ, (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, 1 ≤ l → (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ D t|F t⟧) ω ≤ g t ω * (μ⟦D t|F t⟧) ω)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, (∃ s < t, ω ∈ D s) → (∀ s, s + l ≤ t → ω ∉ D s) → (μ⟦H t|F t⟧) ω ≤ g t ω) (G : ℝ)
    (hG : 0 ≤ G)
    (htotal : ∀ᵐ ω ∂μ, ∑' t, (awaiting D l t).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ≤ ENNReal.ofReal G) :
    μ {ω | ∃ t, ω ∈ H t ∧ ∀ s, s + l ≤ t → ω ∉ D s} ≤ ENNReal.ofReal (r + G) := by
  sorry

/-- **Work that goes on after the grading (after Proposition 8.13).** "Permits in force, jobs still running, and effects
already released count as exposed until they end." `R t` is any event known before round `t`: something of the work
still runs in the round, or its effects still come. Before the first find the race is as before; a round `t` in which
something runs with a find drawn, graded or not, is exposed, and there the chance of a harm given the past is at most `g
t`. Then the chance that a harm ever comes from what runs is at most `r` plus the expected sum of the `g t` over the
exposed rounds. No bound on their number is needed; where they never end and their charges have no finite sum, as with
weights that cannot be recalled, the bound says nothing. -/
theorem exposed_until_ended [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H R : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (hR : ∀ t, MeasurableSet[F t] (R t))
    (r : ℝ) (g : ℕ → Ω → ℝ) (hg : ∀ t, Measurable[F t] (g t))
    (h : ∀ t, ∀ᵐ ω ∂μ, ω ∈ R t → (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω)
    (hfound : ∀ t, ∀ᵐ ω ∂μ, ω ∈ R t → (∀ s < t, ω ∉ D s) → (μ⟦H t ∩ D t|F t⟧) ω ≤ g t ω * (μ⟦D t|F t⟧) ω)
    (hlive : ∀ t, ∀ᵐ ω ∂μ, ω ∈ R t → (∃ s < t, ω ∈ D s) → (μ⟦H t|F t⟧) ω ≤ g t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∈ R t} ≤ ENNReal.ofReal r +
      ∫⁻ ω, ∑' t, ({ω | ∃ s ≤ t, ω ∈ D s} ∩ R t).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ∂μ := by
  sorry

/-! ### 4. What is drawn once a round -/

/-- (helper) A conditional chance is that with a second event plus that without it. -/
theorem cond_split {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (W D : Set Ω)
    (hW : MeasurableSet W) (hD : MeasurableSet D) :
    ∀ᵐ ω ∂μ, (μ⟦W|m⟧) ω = (μ⟦D ∩ W|m⟧) ω + (μ⟦W ∩ Dᶜ|m⟧) ω := by
  sorry

/-- **What is drawn once a round, over `M` starts, from the state's own event (after Proposition 8.13).** `W t` is the
event that a blind state of the round meets all of its tests and its work together. Given the past, while fewer than `M`
finds have come: the round's tests find the state, when it is there, with chance at least `κ t`; and with no find the
work does severe harm through it, where it is there, with chance at most `g t`. Both may change with the round and the
past. If `g t (1 − κ t) ≤ r κ t` in every round, the chance that a severe harm ever comes through such a state is at
most `M r`, however many tests a round has. -/
theorem shared_state_starts [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H W : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (hW : ∀ t, MeasurableSet (W t))
    (g κ : ℕ → Ω → ℝ) (hg0 : ∀ t ω, 0 ≤ g t ω) (r : ℝ) (hr : 0 ≤ r)
    (hgr : ∀ t ω, g t ω * (1 - κ t ω) ≤ r * κ t ω) (M : ℕ)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M → κ t ω * (μ⟦W t|F t⟧) ω ≤ (μ⟦D t ∩ W t|F t⟧) ω)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g t ω * (μ⟦W t ∩ (D t)ᶜ|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ BlindRace.stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * r) := by
  sorry

/-- **The charge `g (1 − κ) / κ` a start.** As `shared_state_starts`, with one `g` and one `κ > 0` for every round. -/
theorem shared_state_charge [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H W : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (hW : ∀ t, MeasurableSet (W t))
    (g κ : ℝ) (hg0 : 0 ≤ g) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (M : ℕ)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M → κ * (μ⟦W t|F t⟧) ω ≤ (μ⟦D t ∩ W t|F t⟧) ω)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g * (μ⟦W t ∩ (D t)ᶜ|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ BlindRace.stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * (g * (1 - κ) / κ)) := by
  sorry

/-- **A state that begins after the tests and lasts until the next, with charges that change (after Proposition 8.13).**
`W t` is the event that the work of round `t` meets a blind state of the round, one that may have begun after the
round's tests. With no find, harm has chance at most `g t` where the work meets it; and if the work of round `t` met it,
the tests of round `t + 1` find it with chance at least `κ (t + 1)`. If `g t ≤ r κ (t + 1)` in every round, the chance
that a severe harm ever comes through such a state, over `M` starts, is at most `M r`; with one `g` and one `κ`, `r = g
/ κ`, as in `Veil.BlindRace.lasting_state_race`. Here `F t` holds all that has happened before round `t`, seen or not.
-/
theorem lasting_state_charges [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H W : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hW : ∀ t, MeasurableSet[F (t + 1)] (W t))
    (hH : ∀ t, MeasurableSet (H t)) (g κ : ℕ → Ω → ℝ) (hg : ∀ t, Measurable[F t] (g t)) (r : ℝ) (hr : 0 ≤ r)
    (hgr : ∀ t ω, g t ω ≤ r * κ (t + 1) ω) (M : ℕ)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g t ω * (μ⟦W t ∩ (D t)ᶜ|F t⟧) ω)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, ω ∈ W t → BlindRace.stopsBefore D (t + 1) ω < M →
      κ (t + 1) ω ≤ (μ⟦D (t + 1)|F (t + 1)⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ BlindRace.stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * r) := by
  sorry

/-- **A start that ends without a find needs no tests after its last round.** As `lasting_state_charges`, where a start
may also end with no find, at a time that depends on the past: `Q t`, known before round `t`, is the event that no work
runs in round `t` because the work was ended or is about to change. The tests of round `t + 1` must find a state that
the work of round `t` met only where work goes on. A start then ends with a find or with such a round, and over `M`
starts, counted by both, the chance of a severe harm through such a state is at most `M r`. -/
theorem lasting_state_last_round [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H W Q : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hW : ∀ t, MeasurableSet[F (t + 1)] (W t))
    (hQ : ∀ t, MeasurableSet[F t] (Q t)) (hH : ∀ t, MeasurableSet (H t)) (g κ : ℕ → Ω → ℝ)
    (hg : ∀ t, Measurable[F t] (g t)) (hκ : ∀ t ω, κ t ω ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) (hr : 0 ≤ r)
    (hgr : ∀ t ω, g t ω ≤ r * κ (t + 1) ω) (M : ℕ)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, ω ∉ Q t → BlindRace.stopsBefore (fun t => D t ∪ Q t) t ω < M →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g t ω * (μ⟦W t ∩ (D t)ᶜ|F t⟧) ω)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, ω ∈ W t → ω ∉ Q (t + 1) → BlindRace.stopsBefore (fun t => D t ∪ Q t) (t + 1) ω < M →
      κ (t + 1) ω ≤ (μ⟦D (t + 1)|F (t + 1)⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ ω ∉ Q t ∧ BlindRace.stopsBefore (fun t => D t ∪ Q t) t ω < M} ≤
      ENNReal.ofReal (M * r) := by
  sorry

/-- **The charges of the two parts of the common cause add (after Proposition 8.13).** `W₁ t` is a blind state of the
round that meets all of its tests and its work, `W₂ t` one that the work of the round meets though it may have begun
after the tests, and that lasts until the next round's tests; `H₁ t` and `H₂ t` are the severe harms through each. With
the premises of `shared_state_starts` for the first at `r₁` and of `lasting_state_charges` for the second at `r₂`, the
chance that a severe harm ever comes through either, over `M` starts, is at most `M (r₁ + r₂)`: with one `g` and one `κ`
for both, `g (1 − κ) / κ + g / κ` a start. Nothing is asked of how the two parts hang together.
(`Veil.BlindRace.charges_add` adds two charges of the race's own form.) -/
theorem common_cause_adds [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H₁ H₂ W₁ W₂ : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hW₁ : ∀ t, MeasurableSet (W₁ t))
    (hW₂ : ∀ t, MeasurableSet[F (t + 1)] (W₂ t)) (hH₁ : ∀ t, MeasurableSet (H₁ t)) (hH₂ : ∀ t, MeasurableSet (H₂ t))
    (g₁ κ₁ g₂ κ₂ : ℕ → Ω → ℝ) (hg₁ : ∀ t ω, 0 ≤ g₁ t ω) (hg₂ : ∀ t, Measurable[F t] (g₂ t)) (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁)
    (hr₂ : 0 ≤ r₂) (hgr₁ : ∀ t ω, g₁ t ω * (1 - κ₁ t ω) ≤ r₁ * κ₁ t ω)
    (hgr₂ : ∀ t ω, g₂ t ω ≤ r₂ * κ₂ (t + 1) ω) (M : ℕ)
    (hfind₁ : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M → κ₁ t ω * (μ⟦W₁ t|F t⟧) ω ≤ (μ⟦D t ∩ W₁ t|F t⟧) ω)
    (hharm₁ : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M →
      (μ⟦H₁ t ∩ (D t)ᶜ|F t⟧) ω ≤ g₁ t ω * (μ⟦W₁ t ∩ (D t)ᶜ|F t⟧) ω)
    (hharm₂ : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M →
      (μ⟦H₂ t ∩ (D t)ᶜ|F t⟧) ω ≤ g₂ t ω * (μ⟦W₂ t ∩ (D t)ᶜ|F t⟧) ω)
    (hfind₂ : ∀ t, ∀ᵐ ω ∂μ, ω ∈ W₂ t → BlindRace.stopsBefore D (t + 1) ω < M →
      κ₂ (t + 1) ω ≤ (μ⟦D (t + 1)|F (t + 1)⟧) ω) :
    μ {ω | ∃ t, ω ∈ H₁ t ∪ H₂ t ∧ ω ∉ D t ∧ BlindRace.stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * (r₁ + r₂)) := by
  sorry

/-! ### 5. Tests less often blind than the work -/

omit mΩ in
/-- (helper) With no delay every find ends a start. -/
theorem no_delay (D : ℕ → Set Ω) : endsStart D 0 = D ∧ (∀ t, noneWaiting D 0 t = Set.univ) ∧
    (∀ t, exposed D 0 t = ∅) ∧ ∀ t ω, ended D 0 t ω = BlindRace.stopsBefore D t ω := by
  sorry

/-- **What the race does not bound is added in every round at work.** If, while fewer than `M` finds have come, the
chance of a harm with no find is, given the past, at most `r` times the chance of a find plus `a t`, a quantity of the
past, then the chance of a harm, ever, is at most `M r` plus the expected sum of the `a t` of the rounds at work.
(`Veil.BlindRace.race_and_ledger` asks for a bound on that sum on every path.) -/
theorem race_plus_gap [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (r : ℝ) (hr : 0 ≤ r) (M : ℕ)
    (a : ℕ → Ω → ℝ) (ha : ∀ t, Measurable[F t] (a t))
    (h : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ r * (μ⟦D t|F t⟧) ω + a t ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ BlindRace.stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * r) +
      ∫⁻ ω, ∑' t, {ω | BlindRace.stopsBefore D t ω < M}.indicator (fun ω => ENNReal.ofReal (a t ω)) ω ∂μ := by
  sorry

/-- **Tests blind less often than the work, case (i) (after Proposition 8.13).** As Proposition 8.13(d)(i) over `M`
starts, but the work's draw may be blind with a chance up to `Δ t` higher than the tests' (`x + Δ` in place of `x`).
Every quantity may change with the round and the past. That part is not raced: the chance of a harm, ever, is at most `M
r` plus the expected sum of `g t · Δ t` over the rounds at work. (`Veil.BlindRace.blind_race_gap` has the case of a sum
within `L₀` on every path.) -/
theorem gap_independent [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x κ g Δ : ℕ → Ω → ℝ) (B : ℕ → Ω → ℕ)
    (hx : ∀ t ω, 0 ≤ x t ω) (hκ : ∀ t ω, 0 ≤ κ t ω) (hκx : ∀ t ω, κ t ω * x t ω ≤ 1) (r : ℝ) (hr : 0 ≤ r)
    (hgr : ∀ t ω, g t ω ≤ r * (κ t ω * B t ω)) (M : ℕ) (hgm : ∀ t, Measurable[F t] (g t))
    (hΔm : ∀ t, Measurable[F t] (Δ t)) (h0 : ∀ t ω, 0 ≤ g t ω * Δ t ω)
    (hdraws : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M → (μ⟦(D t)ᶜ|F t⟧) ω ≤ (1 - κ t ω * x t ω) ^ B t ω)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g t ω * (x t ω + Δ t ω) * (μ⟦(D t)ᶜ|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ BlindRace.stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * r) +
      ∫⁻ ω, ∑' t, {ω | BlindRace.stopsBefore D t ω < M}.indicator
        (fun ω => ENNReal.ofReal (g t ω * Δ t ω)) ω ∂μ := by
  sorry

/-- **Tests blind less often than the work, case (iii).** As `gap_independent`, with the draws of a round depending on
each other in any way: a round's tests find a blind draw with chance at least `κ t · x t`, and the work's draw is blind
with chance at most `x t + Δ t`. Then `B` is read as `1`: with `g t ≤ r κ t`, the same bound holds. -/
theorem gap_any_dependence [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (x κ g Δ : ℕ → Ω → ℝ)
    (hx : ∀ t ω, 0 ≤ x t ω) (r : ℝ) (hr : 0 ≤ r) (hgr : ∀ t ω, g t ω ≤ r * κ t ω) (M : ℕ)
    (hgm : ∀ t, Measurable[F t] (g t)) (hΔm : ∀ t, Measurable[F t] (Δ t))
    (hfind : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M → κ t ω * x t ω ≤ (μ⟦D t|F t⟧) ω)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g t ω * (x t ω + Δ t ω)) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ BlindRace.stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * r) +
      ∫⁻ ω, ∑' t, {ω | BlindRace.stopsBefore D t ω < M}.indicator
        (fun ω => ENNReal.ofReal (g t ω * Δ t ω)) ω ∂μ := by
  sorry

end Starts

end Veil.LateGrading
