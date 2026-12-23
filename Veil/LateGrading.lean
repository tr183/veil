/-
veil: release 57, tests graded late, at each round's own charge, over any number of starts (after Proposition 8.13).
PROOFS, 23 December 2026.
The statements are those of statements/LateGrading_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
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
  have hcm : Measurable (μ⁻[f|m]) := measurable_condLExp' m μ f
  refine Measurable.ennreal_induction (mα := m)
    (motive := fun G => ∫⁻ ω, G ω * (μ⁻[f|m]) ω ∂μ = ∫⁻ ω, G ω * f ω ∂μ) ?_ ?_ ?_ hG
  · intro c s hs
    have h1 : ∀ k : Ω → ℝ≥0∞, Measurable k → ∫⁻ ω, s.indicator (fun _ => c) ω * k ω ∂μ = c * ∫⁻ ω in s, k ω ∂μ := by
      intro k hk
      rw [← lintegral_const_mul c hk, ← lintegral_indicator (hm _ hs)]
      refine lintegral_congr fun ω => ?_
      by_cases h : ω ∈ s
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
    rw [h1 _ hcm, h1 _ hf, setLIntegral_condLExp hm μ f hs]
  · intro G₁ G₂ _ hG₁ _ h₁ h₂
    have h3 : ∀ k : Ω → ℝ≥0∞, Measurable k → Measurable fun ω => G₁ ω * k ω := fun k hk =>
      (hG₁.mono hm le_rfl).mul hk
    simp only [Pi.add_apply, add_mul]
    rw [lintegral_add_left (h3 _ hcm), lintegral_add_left (h3 _ hf), h₁, h₂]
  · intro G hG hmono h
    have h1 : ∀ k : Ω → ℝ≥0∞, Measurable k →
        ∫⁻ ω, (⨆ n, G n ω) * k ω ∂μ = ⨆ n, ∫⁻ ω, G n ω * k ω ∂μ := by
      intro k hk
      simp only [ENNReal.iSup_mul]
      exact lintegral_iSup (fun n => ((hG n).mono hm le_rfl).mul hk) fun i j hij ω =>
        mul_le_mul_left (hmono hij ω) _
    rw [h1 _ hcm, h1 _ hf]
    exact iSup_congr h

/-- (helper) One round. If on an event `J` of the past the chance of `E` given the past is at most `G` times that of `D`
plus `a`, with `G` a quantity of the past, then `E ∩ J` has chance at most the mean of `G` over `D ∩ J` plus the mean of
`a` over `J`. -/
theorem round_charge {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (E D J : Set Ω) (hE : MeasurableSet E) (hD : MeasurableSet D) (hJ : MeasurableSet[m] J) (G a : Ω → ℝ)
    (hG : Measurable[m] G) (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ G ω * (μ⟦D|m⟧) ω + a ω) :
    μ (E ∩ J) ≤ ∫⁻ ω, (D ∩ J).indicator (fun ω => ENNReal.ofReal (G ω)) ω ∂μ +
      ∫⁻ ω, J.indicator (fun ω => ENNReal.ofReal (a ω)) ω ∂μ := by
  have hJ' : MeasurableSet J := hm _ hJ
  have hGm : Measurable[m] fun ω => ENNReal.ofReal (G ω) := ENNReal.measurable_ofReal.comp hG
  have hD1 : Measurable (D.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hD
  have h1 : μ (E ∩ J) = ∫⁻ ω in J, (μ⁻[E.indicator 1|m]) ω ∂μ := by
    rw [setLIntegral_condLExp hm μ _ hJ, lintegral_indicator_one hE, Measure.restrict_apply hE]
  have h2 : ∫⁻ ω, (D ∩ J).indicator (fun ω => ENNReal.ofReal (G ω)) ω ∂μ =
      ∫⁻ ω in J, ENNReal.ofReal (G ω) * (μ⁻[D.indicator 1|m]) ω ∂μ := by
    have h3 := lintegral_mul_cond (μ := μ) hm (J.indicator fun ω => ENNReal.ofReal (G ω)) (D.indicator 1)
      (hGm.indicator hJ) hD1
    have h4 : ∀ k : Ω → ℝ≥0∞, ∫⁻ ω, J.indicator (fun ω => ENNReal.ofReal (G ω)) ω * k ω ∂μ =
        ∫⁻ ω in J, ENNReal.ofReal (G ω) * k ω ∂μ := by
      intro k
      rw [← lintegral_indicator hJ']
      refine lintegral_congr fun ω => ?_
      by_cases h5 : ω ∈ J
      · rw [Set.indicator_of_mem h5, Set.indicator_of_mem h5]
      · rw [Set.indicator_of_notMem h5, Set.indicator_of_notMem h5, zero_mul]
    rw [← h4, h3]
    refine lintegral_congr fun ω => ?_
    by_cases h5 : ω ∈ J <;> by_cases h6 : ω ∈ D <;> simp [h5, h6]
  have hmul : Measurable fun ω => ENNReal.ofReal (G ω) * (μ⁻[D.indicator 1|m]) ω :=
    (hGm.mono hm le_rfl).mul (measurable_condLExp' m μ _)
  rw [h1, h2, lintegral_indicator hJ', ← lintegral_add_left hmul]
  refine lintegral_mono_ae ((ae_restrict_iff' hJ').2 ?_)
  filter_upwards [LedgerSpace.cond_ennreal (μ := μ) (m := m) E hE, LedgerSpace.cond_ennreal (μ := μ) (m := m) D hD,
    BlindRace.cond_nonneg (m := m) (μ := μ) D, h] with ω h3 h4 h5 h6 h7
  rw [h3, h4, ← ENNReal.ofReal_mul' h5]
  exact (ENNReal.ofReal_le_ofReal (h6 h7)).trans ENNReal.ofReal_add_le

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
  rw [endsStart]; rfl

/-- (helper) A first find is known after its round, graded or not. -/
theorem endsStart_known (F : Filtration ℕ mΩ) (D : ℕ → Set Ω) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (l t : ℕ) :
    MeasurableSet[F (t + 1)] (endsStart D l t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have h1 : noneWaiting D l t = ⋂ s ∈ Set.Iio t, ⋂ _ : t < s + l, (endsStart D l s)ᶜ := by
      ext ω; simp [noneWaiting]
    rw [endsStart_eq, h1]
    refine (hD t).inter (MeasurableSet.biInter (Set.to_countable _) fun s hs => MeasurableSet.iInter fun _ => ?_)
    exact (F.mono (Nat.succ_le_succ (le_of_lt hs)) _ (ih s hs)).compl

/-- (helper) Whether a find awaits its grading is known before the round, since the past holds ungraded results. -/
theorem noneWaiting_known (F : Filtration ℕ mΩ) (D : ℕ → Set Ω) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (l t : ℕ) :
    MeasurableSet[F t] (noneWaiting D l t) := by
  have h1 : noneWaiting D l t = ⋂ s ∈ Set.Iio t, ⋂ _ : t < s + l, (endsStart D l s)ᶜ := by
    ext ω; simp [noneWaiting]
  rw [h1]
  refine MeasurableSet.biInter (Set.to_countable _) fun s hs => MeasurableSet.iInter fun _ => ?_
  exact (F.mono (Nat.succ_le_of_lt hs) _ (endsStart_known F D hD l s)).compl

/-- (helper) The number of starts ended is known before the round. -/
theorem ended_known (F : Filtration ℕ mΩ) (D : ℕ → Set Ω) (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (l t : ℕ) :
    Measurable[F t] (ended D l t) := by
  unfold ended
  refine Finset.measurable_fun_sum _ fun s hs => ?_
  have h1 : s < t := mem_range.1 (mem_filter.1 hs).1
  exact measurable_const.indicator (F.mono (Nat.succ_le_of_lt h1) _ (endsStart_known F D hD l s))

omit mΩ in
/-- (helper) The number of starts ended does not fall. -/
theorem ended_mono (D : ℕ → Set Ω) (l : ℕ) (ω : Ω) : Monotone fun t => ended D l t ω := by
  intro s t hst
  refine sum_le_sum_of_subset fun u hu => ?_
  rw [mem_filter, mem_range] at hu ⊢
  omega

omit mΩ in
/-- (helper) In the round of a start's first find, every earlier first find has been graded. -/
theorem ended_at_find (D : ℕ → Set Ω) (l t : ℕ) (ω : Ω) (h : ω ∈ noneWaiting D l t) :
    ended D l t ω = BlindRace.stopsBefore (endsStart D l) t ω := by
  unfold ended BlindRace.stopsBefore
  refine sum_subset (filter_subset _ _) fun s hs hs' => ?_
  rw [mem_filter, not_and] at hs'
  exact Set.indicator_of_notMem (h s (mem_range.1 hs) (by have := hs' hs; omega)) _

omit mΩ in
/-- (helper) At most `M` of the finds come while fewer than `M` have come. -/
theorem finds_le (E : ℕ → Set Ω) (M : ℕ) (ω : Ω) :
    ∑' t, (E t ∩ {ω | BlindRace.stopsBefore E t ω < M}).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ M := by
  have key : ∀ T, ∑ t ∈ range T, (E t ∩ {ω | BlindRace.stopsBefore E t ω < M}).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
      (min (BlindRace.stopsBefore E T ω) M : ℕ) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, BlindRace.stopsBefore_succ]
      by_cases h1 : ω ∈ E T
      · by_cases h2 : BlindRace.stopsBefore E T ω < M
        · have h3 : ω ∈ E T ∩ {ω | BlindRace.stopsBefore E T ω < M} := ⟨h1, h2⟩
          rw [Set.indicator_of_mem h3, Set.indicator_of_mem h1]
          refine (add_le_add ih le_rfl).trans ?_
          have h4 : min (BlindRace.stopsBefore E T ω) M + 1 ≤ min (BlindRace.stopsBefore E T ω + 1) M := by omega
          exact_mod_cast h4
        · have h3 : ω ∉ E T ∩ {ω | BlindRace.stopsBefore E T ω < M} := fun h => h2 h.2
          rw [Set.indicator_of_notMem h3, add_zero]
          refine ih.trans ?_
          have h4 : min (BlindRace.stopsBefore E T ω) M ≤
              min (BlindRace.stopsBefore E T ω + (E T).indicator (fun _ => 1) ω) M := min_le_min (by omega) le_rfl
          exact_mod_cast h4
      · have h3 : ω ∉ E T ∩ {ω | BlindRace.stopsBefore E T ω < M} := fun h => h1 h.1
        rw [Set.indicator_of_notMem h3, Set.indicator_of_notMem h1, add_zero, add_zero]
        exact ih
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun T => (key T).trans ?_
  exact_mod_cast min_le_right _ _

/-- (helper) A sum over the rounds, counted `i` rounds later. -/
theorem tsum_later (f : ℕ → ℝ≥0∞) (i : ℕ) : ∑' t, (if i ≤ t then f (t - i) else 0) = ∑' t, f t := by
  have h1 : Function.support (fun t => if i ≤ t then f (t - i) else 0) ⊆ Set.range fun t => t + i := by
    intro t ht
    by_cases h : i ≤ t
    · exact ⟨t - i, by simp only []; omega⟩
    · exact absurd (ite_eq_right h) ht
  rw [← (add_left_injective i).tsum_eq h1]
  refine tsum_congr fun t => ?_
  rw [ite_eq_left (by omega : i ≤ t + i), show t + i - i = t by omega]

omit mΩ in
/-- (helper) An exposed round is one of the `l` rounds from its find on. -/
theorem exposed_of_find (D : ℕ → Set Ω) (l M : ℕ) (ω : Ω) (t : ℕ) :
    (exposed D l t ∩ {ω | ended D l t ω < M}).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤
      ∑ i ∈ range l, if i ≤ t then (endsStart D l (t - i) ∩
        {ω | BlindRace.stopsBefore (endsStart D l) (t - i) ω < M}).indicator (fun _ => (1 : ℝ≥0∞)) ω else 0 := by
  by_cases h2 : ω ∈ exposed D l t ∩ {ω | ended D l t ω < M}
  · rw [Set.indicator_of_mem h2]
    obtain ⟨⟨s, hs, hl, hE⟩, hM⟩ := h2
    have h5 : t - (t - s) = s := by omega
    have h3 : ω ∈ endsStart D l (t - (t - s)) ∩
        {ω | BlindRace.stopsBefore (endsStart D l) (t - (t - s)) ω < M} := by
      rw [h5]
      have h4 := ended_at_find D l s ω (by rw [endsStart_eq] at hE; exact hE.2)
      refine ⟨hE, ?_⟩
      rw [Set.mem_ofPred_eq, ← h4]
      exact (ended_mono D l ω hs).trans_lt hM
    refine le_trans ?_ (single_le_sum (fun i _ => zero_le) (mem_range.2 (by omega : t - s < l)))
    rw [ite_eq_left (by omega : t - s ≤ t), Set.indicator_of_mem h3]
  · rw [Set.indicator_of_notMem h2]; exact zero_le

omit mΩ in
/-- **At most `M l` rounds are exposed.** Over `M` starts, on every path, at most `l` rounds of each start run between
the drawing of its first find and the grading. -/
theorem exposed_count (D : ℕ → Set Ω) (l M : ℕ) (ω : Ω) :
    ∑' t, (exposed D l t ∩ {ω | ended D l t ω < M}).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ (M * l : ℕ) := by
  refine (_root_.tsum_le_tsum (exposed_of_find D l M ω)).trans ?_
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  have h1 : ∀ i ∈ range l, ∑' t, (if i ≤ t then (endsStart D l (t - i) ∩
      {ω | BlindRace.stopsBefore (endsStart D l) (t - i) ω < M}).indicator (fun _ => (1 : ℝ≥0∞)) ω else 0) ≤
      (M : ℝ≥0∞) := fun i _ =>
    (tsum_later (fun t => (endsStart D l t ∩
      {ω | BlindRace.stopsBefore (endsStart D l) t ω < M}).indicator (fun _ => (1 : ℝ≥0∞)) ω) i).trans_le
      (finds_le (endsStart D l) M ω)
  refine (sum_le_sum h1).trans (le_of_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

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
  have hDm : ∀ t, MeasurableSet (D t) := fun t => F.le _ _ (hD t)
  have hEm : ∀ t, MeasurableSet (endsStart D l t) := fun t => F.le _ _ (endsStart_known F D hD l t)
  have hc : ∀ t, MeasurableSet[F t] {ω | ended D l t ω < M} := fun t => ended_known F D hD l t measurableSet_Iio
  have hw : ∀ t, MeasurableSet[F t] (noneWaiting D l t) := fun t => noneWaiting_known F D hD l t
  have hJ : ∀ t, MeasurableSet[F t] (noneWaiting D l t ∩ {ω | ended D l t ω < M}) := fun t => (hw t).inter (hc t)
  have hJ' : ∀ t, MeasurableSet[F t] ((noneWaiting D l t)ᶜ ∩ {ω | ended D l t ω < M}) := fun t =>
    (hw t).compl.inter (hc t)
  set J := fun t => noneWaiting D l t ∩ {ω | ended D l t ω < M} with hJdef
  set J' := fun t => (noneWaiting D l t)ᶜ ∩ {ω | ended D l t ω < M} with hJdef'
  -- a harm with no find, a harm in the round of the find, a harm while the find waits
  have hone : ∀ t, ∀ᵐ ω ∂μ, (μ⟦(Set.univ : Set Ω)|F t⟧) ω = 1 := fun t => Eventually.of_forall fun ω => by
    rw [Set.indicator_univ, condExp_const (F.le t)]
  have h1 : ∀ t, μ (H t ∩ (D t)ᶜ ∩ J t) ≤ ENNReal.ofReal r * μ (D t ∩ J t) +
      ∫⁻ ω, (J t).indicator (fun ω => ENNReal.ofReal (a t ω)) ω ∂μ := fun t => by
    have h2 := round_charge (μ := μ) (F.le t) (H t ∩ (D t)ᶜ) (D t) (J t) ((hH t).inter (hDm t).compl) (hDm t) (hJ t)
      (fun _ => r) (a t) measurable_const (by filter_upwards [h t] with ω h3 h4; exact h3 h4.2 h4.1)
    rwa [lintegral_indicator_const ((hDm t).inter (F.le t _ (hJ t)))] at h2
  have h2 : ∀ t, 1 ≤ l → μ (H t ∩ D t ∩ J t) ≤
      ∫⁻ ω, (D t ∩ J t).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ∂μ := fun t hl => by
    have h3 := round_charge (μ := μ) (F.le t) (H t ∩ D t) (D t) (J t) ((hH t).inter (hDm t)) (hDm t) (hJ t)
      (g t) (fun _ => 0) (hg t) (by filter_upwards [hfound t] with ω h3 h4; rw [add_zero]; exact h3 hl h4.2 h4.1)
    simpa using h3
  have h3 : ∀ t, μ (H t ∩ J' t) ≤ ∫⁻ ω, (J' t).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ∂μ := fun t => by
    have h4 := round_charge (μ := μ) (F.le t) (H t) Set.univ (J' t) (hH t) MeasurableSet.univ (hJ' t)
      (g t) (fun _ => 0) (hg t) (by
        filter_upwards [hlive t, hone t] with ω h4 h5 h6; rw [add_zero, h5, mul_one]; exact h4 h6.2 h6.1)
    simpa using h4
  -- the finds of the starts at work are the counted finds
  have hfind : ∀ t, D t ∩ J t ⊆ endsStart D l t ∩ {ω | BlindRace.stopsBefore (endsStart D l) t ω < M} := by
    rintro t ω ⟨h4, h5, h6⟩
    refine ⟨by rw [endsStart_eq]; exact ⟨h4, h5⟩, ?_⟩
    rw [Set.mem_ofPred_eq, ← ended_at_find D l t ω h5]
    exact h6
  have hstops : ∑' t, μ (D t ∩ J t) ≤ M :=
    (_root_.tsum_le_tsum fun t => measure_mono (hfind t)).trans
      (BlindRace.stops_le_starts F _ (fun t => endsStart_known F D hD l t) M)
  -- the charge of an exposed round is met once: in the find's round or while it waits
  have hexp : ∀ t ω, (if 1 ≤ l then (D t ∩ J t).indicator (fun ω => ENNReal.ofReal (g t ω)) ω else 0) +
      (J' t).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ≤
      (exposed D l t ∩ {ω | ended D l t ω < M}).indicator (fun ω => ENNReal.ofReal (g t ω)) ω := by
    intro t ω
    by_cases hM : ended D l t ω < M
    · by_cases h4 : ω ∈ noneWaiting D l t
      · have h5 : ω ∉ J' t := fun h => h.1 h4
        rw [Set.indicator_of_notMem h5, add_zero]
        by_cases hl : 1 ≤ l
        · rw [ite_eq_left hl]
          refine Set.indicator_le_indicator_of_subset (fun ω' h6 => ?_) (fun _ => zero_le) ω
          exact ⟨⟨t, le_rfl, by omega, by rw [endsStart_eq]; exact ⟨h6.1, h6.2.1⟩⟩, h6.2.2⟩
        · rw [ite_eq_right hl]; exact zero_le
      · have h5 : ω ∉ D t ∩ J t := fun h => h4 h.2.1
        rw [Set.indicator_of_notMem h5, ite_self, zero_add]
        have h6 : ω ∈ exposed D l t ∩ {ω | ended D l t ω < M} := by
          simp only [noneWaiting, Set.mem_ofPred_eq, not_forall, not_not] at h4
          obtain ⟨s, hs, hl, hE⟩ := h4
          exact ⟨⟨s, hs.le, hl, hE⟩, hM⟩
        rw [Set.indicator_of_mem h6, Set.indicator_of_mem (show ω ∈ J' t from ⟨h4, hM⟩)]
    · have h5 : ω ∉ J' t := fun h => hM h.2
      have h6 : ω ∉ D t ∩ J t := fun h => hM h.2.2
      rw [Set.indicator_of_notMem h5, Set.indicator_of_notMem h6, ite_self, add_zero]
      exact zero_le
  have hgm : ∀ t, Measurable fun ω => ENNReal.ofReal (g t ω) := fun t =>
    ENNReal.measurable_ofReal.comp ((hg t).mono (F.le t) le_rfl)
  set A : ℕ → Set Ω := fun t => {ω | ω ∈ H t ∧ ended D l t ω < M ∧ (l = 0 → ω ∉ D t)} with hA
  have hround : ∀ t, μ (A t) ≤ ENNReal.ofReal r * μ (D t ∩ J t) +
      ∫⁻ ω, (J t).indicator (fun ω => ENNReal.ofReal (a t ω)) ω ∂μ +
      ∫⁻ ω, (exposed D l t ∩ {ω | ended D l t ω < M}).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ∂μ := by
    intro t
    have hAt : A t ⊆ (H t ∩ (D t)ᶜ ∩ J t) ∪ ((if 1 ≤ l then H t ∩ D t ∩ J t else ∅) ∪ H t ∩ J' t) := by
      rintro ω ⟨h4, h5, h6⟩
      by_cases h7 : ω ∈ noneWaiting D l t
      · by_cases h8 : ω ∈ D t
        · right; left
          have hl : 1 ≤ l := by by_contra hl; exact h6 (by omega) h8
          rw [ite_eq_left hl]
          exact ⟨⟨h4, h8⟩, h7, h5⟩
        · exact Or.inl ⟨⟨h4, h8⟩, h7, h5⟩
      · exact Or.inr (Or.inr ⟨h4, h7, h5⟩)
    have h4 : μ (if 1 ≤ l then H t ∩ D t ∩ J t else ∅) ≤
        ∫⁻ ω, (if 1 ≤ l then (D t ∩ J t).indicator (fun ω => ENNReal.ofReal (g t ω)) ω else 0) ∂μ := by
      by_cases hl : 1 ≤ l
      · simp only [ite_eq_left hl]; exact h2 t hl
      · simp only [ite_eq_right hl, measure_empty]; exact zero_le
    have h5 : μ (if 1 ≤ l then H t ∩ D t ∩ J t else ∅) + μ (H t ∩ J' t) ≤
        ∫⁻ ω, (exposed D l t ∩ {ω | ended D l t ω < M}).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ∂μ := by
      refine (add_le_add h4 (h3 t)).trans ?_
      rw [← lintegral_add_right _ ((hgm t).indicator (F.le t _ (hJ' t)))]
      exact lintegral_mono (hexp t)
    calc μ (A t) ≤ _ := measure_mono hAt
      _ ≤ μ (H t ∩ (D t)ᶜ ∩ J t) + (μ (if 1 ≤ l then H t ∩ D t ∩ J t else ∅) + μ (H t ∩ J' t)) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ _ := add_le_add (h1 t) h5
  have hset : {ω | ∃ t, ω ∈ H t ∧ ended D l t ω < M ∧ (l = 0 → ω ∉ D t)} = ⋃ t, A t := by
    ext ω
    rw [Set.mem_iUnion]
    exact Iff.rfl
  have hsum : ∀ (S : ℕ → Set Ω) (f : ℕ → Ω → ℝ), (∀ t, MeasurableSet (S t)) → (∀ t, Measurable (f t)) →
      ∑' t, ∫⁻ ω, (S t).indicator (fun ω => ENNReal.ofReal (f t ω)) ω ∂μ =
        ∫⁻ ω, ∑' t, (S t).indicator (fun ω => ENNReal.ofReal (f t ω)) ω ∂μ := fun S f hS hf =>
    (lintegral_tsum fun t => ((ENNReal.measurable_ofReal.comp (hf t)).indicator (hS t)).aemeasurable).symm
  have hem : ∀ t, MeasurableSet (exposed D l t ∩ {ω | ended D l t ω < M}) := fun t => by
    refine MeasurableSet.inter ?_ (F.le t _ (hc t))
    have h4 : exposed D l t = ⋃ s ∈ Set.Iic t, ⋃ _ : t < s + l, endsStart D l s := by
      ext ω
      simp only [exposed, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Iic, exists_prop]
    rw [h4]
    exact MeasurableSet.biUnion (Set.to_countable _) fun s _ => MeasurableSet.iUnion fun _ => hEm s
  rw [hset]
  refine (measure_iUnion_le _).trans ((_root_.tsum_le_tsum hround).trans ?_)
  rw [_root_.tsum_add, _root_.tsum_add, ENNReal.tsum_mul_left,
    hsum J a (fun t => F.le t _ (hJ t)) fun t => (ha t).mono (F.le t) le_rfl,
    hsum _ g hem fun t => (hg t).mono (F.le t) le_rfl]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  rw [mul_comm (M : ℝ) r, ENNReal.ofReal_mul hr, ENNReal.ofReal_natCast]
  exact mul_le_mul_right hstops _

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
  have h1 := late_grading_with_gap F D H hD hH r hr l M (fun _ _ => 0) g (fun _ => measurable_const) hg
    (fun t => by filter_upwards [h t] with ω h1 h2 h3; rw [add_zero]; exact h1 h2 h3) hfound hlive
  simpa using h1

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
  refine (late_grading_starts F D H hD hH r hr l M g hg h hfound hlive).trans ?_
  rw [ENNReal.ofReal_add (by positivity) hG]
  refine add_le_add le_rfl ((lintegral_mono_ae htotal).trans ?_)
  rw [lintegral_const, measure_univ, mul_one]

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
  have h1 := late_grading_starts_total F D H hD hH r hr l M g hg h hfound hlive (M * (l * c)) (by positivity)
    (Eventually.of_forall fun ω => ?_)
  · rwa [← mul_add] at h1
  · have h2 : ∀ t, (exposed D l t ∩ {ω | ended D l t ω < M}).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ≤
        ENNReal.ofReal c * (exposed D l t ∩ {ω | ended D l t ω < M}).indicator (fun _ => (1 : ℝ≥0∞)) ω := fun t => by
      by_cases h3 : ω ∈ exposed D l t ∩ {ω | ended D l t ω < M}
      · rw [Set.indicator_of_mem h3, Set.indicator_of_mem h3, mul_one]
        exact ENNReal.ofReal_le_ofReal (hgc t ω)
      · rw [Set.indicator_of_notMem h3]; exact zero_le
    refine (_root_.tsum_le_tsum h2).trans ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (exposed_count D l M ω) _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hc]
    congr 1; push_cast; ring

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
  refine late_grading_starts F D H hD hH r hr l M g hg (fun t => ?_) hfound hlive
  have hJ : MeasurableSet[F t] (noneWaiting D l t ∩ {ω | ended D l t ω < M}) :=
    (noneWaiting_known F D hD l t).inter (ended_known F D hD l t measurableSet_Iio)
  have h1 := BlindRace.round_independent (μ := μ) le_rfl (F.le t) (D t) (H t) _ (F.le _ _ (hD t)) hJ (x t) (κ t) (g t)
    (B t) (fun ω => (hx t ω).1) (fun ω => (hκ t ω).1)
    (fun ω => (mul_le_of_le_one_left (hx t ω).1 (hκ t ω).2).trans (hx t ω).2) r hr (hgr t)
    (by filter_upwards [hdraws t] with ω h2 h3; exact h2 h3.2 h3.1)
    (BlindRace.harm_and_clear (D t) (H t) _ (fun ω => g t ω * x t ω) _
      (fun ω => mul_nonneg (hg0 t ω) (hx t ω).1)
      (by filter_upwards [hdraws t] with ω h2 h3; exact h2 h3.2 h3.1)
      (by filter_upwards [hclear t] with ω h2 h3; exact h2 h3.2 h3.1))
  filter_upwards [h1] with ω h2 h3 h4
  exact h2 ⟨h4, h3⟩

/-! ### 3. One start -/

/-- (definition) With one start: round `t` is exposed when a test of a round up to `t` has found a blind draw, and no
find has been graded before the work of round `t`. -/
def awaiting (D : ℕ → Set Ω) (l t : ℕ) : Set Ω := {ω | (∃ s ≤ t, ω ∈ D s) ∧ ∀ s, s + l ≤ t → ω ∉ D s}

omit mΩ in
/-- (helper) The first find of all is the first find of a start. -/
theorem first_find (D : ℕ → Set Ω) (l : ℕ) (ω : Ω) (s : ℕ) (h : ω ∈ D s) : ∃ u ≤ s, ω ∈ endsStart D l u := by
  classical
  have hex : ∃ s, ω ∈ D s := ⟨s, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, ?_⟩
  rw [endsStart_eq]
  refine ⟨Nat.find_spec hex, fun v hv _ hE => Nat.find_min hex hv ?_⟩
  rw [endsStart_eq] at hE
  exact hE.1

omit mΩ in
/-- (helper) With one start, work goes on until a find is graded. -/
theorem one_start (D : ℕ → Set Ω) (l t : ℕ) (ω : Ω) : ended D l t ω < 1 ↔ ∀ s < t, s + l ≤ t → ω ∉ D s := by
  rw [Nat.lt_one_iff, ended, sum_eq_zero_iff]
  constructor
  · intro h s hs hl hDs
    obtain ⟨u, hu, hE⟩ := first_find D l ω s hDs
    have h1 := h u (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩)
    rw [Set.indicator_of_mem hE] at h1
    exact one_ne_zero h1
  · intro h s hs
    rw [mem_filter, mem_range] at hs
    refine Set.indicator_of_notMem (fun hE => h s hs.1 hs.2 ?_) _
    rw [endsStart_eq] at hE
    exact hE.1

omit mΩ in
/-- (helper) With one start at work, none waits exactly when no test has found a blind draw. -/
theorem one_start_waiting (D : ℕ → Set Ω) (l t : ℕ) (ω : Ω) (h : ended D l t ω < 1) :
    ω ∈ noneWaiting D l t ↔ ∀ s < t, ω ∉ D s := by
  constructor
  · intro h1 s hs hDs
    obtain ⟨u, hu, hE⟩ := first_find D l ω s hDs
    by_cases h2 : t < u + l
    · exact h1 u (by omega) h2 hE
    · rw [endsStart_eq] at hE
      exact (one_start D l t ω).1 h u (by omega) (by omega) hE.1
  · intro h1 s hs _ hE
    rw [endsStart_eq] at hE
    exact h1 s hs hE.1

omit mΩ in
/-- (helper) With one start, the exposed rounds are those that await the grading of a find. -/
theorem one_start_exposed (D : ℕ → Set Ω) (l t : ℕ) :
    exposed D l t ∩ {ω | ended D l t ω < 1} = awaiting D l t := by
  ext ω
  constructor
  · rintro ⟨⟨s, hs, hl, hE⟩, h1⟩
    have h2 := (one_start D l t ω).1 h1
    rw [endsStart_eq] at hE
    exact ⟨⟨s, hs, hE.1⟩, fun u hu => h2 u (by omega) hu⟩
  · rintro ⟨⟨s, hs, hDs⟩, h1⟩
    obtain ⟨u, hu, hE⟩ := first_find D l ω s hDs
    have h2 : ω ∈ D u := by rw [endsStart_eq] at hE; exact hE.1
    exact ⟨⟨u, by omega, by by_contra h3; exact h1 u (by omega) h2, hE⟩,
      (one_start D l t ω).2 fun v _ hv => h1 v hv⟩

omit mΩ in
/-- **At most `l` rounds are exposed in one start**, on every path. -/
theorem awaiting_count (D : ℕ → Set Ω) (l : ℕ) (ω : Ω) :
    ∑' t, (awaiting D l t).indicator (fun _ => (1 : ℝ≥0∞)) ω ≤ l := by
  have h1 := exposed_count D l 1 ω
  simpa only [one_start_exposed, one_mul] using h1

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
  have h1 := late_grading_starts F D H hD hH r hr l 1 g hg
    (fun t => by
      filter_upwards [h t] with ω h1 h2 h3; exact h1 ((one_start_waiting D l t ω h2).1 h3))
    (fun t => by
      filter_upwards [hfound t] with ω h1 h2 h3 h4; exact h1 h2 ((one_start_waiting D l t ω h3).1 h4))
    fun t => by
      filter_upwards [hlive t] with ω h1 h2 h3
      rw [one_start_waiting D l t ω h2] at h3
      push Not at h3
      obtain ⟨s, hs, hDs⟩ := h3
      refine h1 ⟨s, hs, hDs⟩ fun u hu hDu => ?_
      rcases Nat.lt_or_ge u t with h4 | h4
      · exact (one_start D l t ω).1 h2 u h4 hu hDu
      · exact (one_start D l t ω).1 h2 s hs (by omega) hDs
  simp only [one_start_exposed, Nat.cast_one, one_mul] at h1
  refine le_trans (measure_mono ?_) h1
  rintro ω ⟨t, h2, h3⟩
  exact ⟨t, h2, (one_start D l t ω).2 fun s _ hs => h3 s hs, fun hl => h3 t (by omega)⟩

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
  refine (late_grading_charges F D H hD hH r hr l g hg h hfound hlive).trans ?_
  rw [ENNReal.ofReal_add hr hG]
  refine add_le_add le_rfl ((lintegral_mono_ae htotal).trans ?_)
  rw [lintegral_const, measure_univ, mul_one]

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
  have hDm : ∀ t, MeasurableSet (D t) := fun t => F.le _ _ (hD t)
  have hN : ∀ t, MeasurableSet[F t] {ω | ∀ s < t, ω ∉ D s} := BlindRace.running_known F D hD
  have hK : ∀ t, MeasurableSet[F t] ({ω | ∀ s < t, ω ∉ D s} ∩ R t) := fun t => (hN t).inter (hR t)
  have hK' : ∀ t, MeasurableSet[F t] ({ω | ∀ s < t, ω ∉ D s}ᶜ ∩ R t) := fun t => (hN t).compl.inter (hR t)
  have hone : ∀ t, ∀ᵐ ω ∂μ, (μ⟦(Set.univ : Set Ω)|F t⟧) ω = 1 := fun t => Eventually.of_forall fun ω => by
    rw [Set.indicator_univ, condExp_const (F.le t)]
  have hgm : ∀ t, Measurable fun ω => ENNReal.ofReal (g t ω) := fun t =>
    ENNReal.measurable_ofReal.comp ((hg t).mono (F.le t) le_rfl)
  have hem : ∀ t, MeasurableSet ({ω | ∃ s ≤ t, ω ∈ D s} ∩ R t) := fun t => by
    have h4 : {ω | ∃ s ≤ t, ω ∈ D s} = ⋃ s ∈ Set.Iic t, D s := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Iic, exists_prop]
    rw [h4]
    exact (MeasurableSet.biUnion (Set.to_countable _) fun s _ => hDm s).inter (F.le t _ (hR t))
  have h1 : ∀ t, μ (H t ∩ (D t)ᶜ ∩ ({ω | ∀ s < t, ω ∉ D s} ∩ R t)) ≤
      ENNReal.ofReal r * μ (D t ∩ ({ω | ∀ s < t, ω ∉ D s} ∩ R t)) := fun t => by
    have h2 := round_charge (μ := μ) (F.le t) (H t ∩ (D t)ᶜ) (D t) _ ((hH t).inter (hDm t).compl) (hDm t) (hK t)
      (fun _ => r) (fun _ => 0) measurable_const (by
        filter_upwards [h t] with ω h3 h4; rw [add_zero]; exact h3 h4.2 h4.1)
    rw [lintegral_indicator_const ((hDm t).inter (F.le t _ (hK t)))] at h2
    simpa using h2
  have h2 : ∀ t, μ (H t ∩ D t ∩ ({ω | ∀ s < t, ω ∉ D s} ∩ R t)) ≤ ∫⁻ ω, (D t ∩ ({ω | ∀ s < t, ω ∉ D s} ∩ R t)).indicator
      (fun ω => ENNReal.ofReal (g t ω)) ω ∂μ := fun t => by
    have h3 := round_charge (μ := μ) (F.le t) (H t ∩ D t) (D t) _ ((hH t).inter (hDm t)) (hDm t) (hK t)
      (g t) (fun _ => 0) (hg t) (by filter_upwards [hfound t] with ω h3 h4; rw [add_zero]; exact h3 h4.2 h4.1)
    simpa using h3
  have h3 : ∀ t, μ (H t ∩ ({ω | ∀ s < t, ω ∉ D s}ᶜ ∩ R t)) ≤ ∫⁻ ω, ({ω | ∀ s < t, ω ∉ D s}ᶜ ∩ R t).indicator
      (fun ω => ENNReal.ofReal (g t ω)) ω ∂μ := fun t => by
    have h4 := round_charge (μ := μ) (F.le t) (H t) Set.univ _ (hH t) MeasurableSet.univ (hK' t)
      (g t) (fun _ => 0) (hg t) (by
        filter_upwards [hlive t, hone t] with ω h4 h5 h6
        rw [add_zero, h5, mul_one]
        refine h4 h6.2 ?_
        have h7 := h6.1
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at h7
        push Not at h7
        exact h7)
    simpa using h4
  have hexp : ∀ t ω, (D t ∩ ({ω | ∀ s < t, ω ∉ D s} ∩ R t)).indicator (fun ω => ENNReal.ofReal (g t ω)) ω +
      ({ω | ∀ s < t, ω ∉ D s}ᶜ ∩ R t).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ≤
      ({ω | ∃ s ≤ t, ω ∈ D s} ∩ R t).indicator (fun ω => ENNReal.ofReal (g t ω)) ω := by
    intro t ω
    by_cases h4 : ω ∈ {ω | ∀ s < t, ω ∉ D s}
    · rw [Set.indicator_of_notMem (fun h => h.1 h4 : ω ∉ {ω | ∀ s < t, ω ∉ D s}ᶜ ∩ R t), add_zero]
      have h5 : D t ∩ ({ω | ∀ s < t, ω ∉ D s} ∩ R t) ⊆ {ω | ∃ s ≤ t, ω ∈ D s} ∩ R t := fun ω' h6 =>
        ⟨⟨t, le_rfl, h6.1⟩, h6.2.2⟩
      exact Set.indicator_le_indicator_of_subset h5 (fun _ => zero_le) ω
    · rw [Set.indicator_of_notMem (fun h => h4 h.2.1 : ω ∉ D t ∩ ({ω | ∀ s < t, ω ∉ D s} ∩ R t)), zero_add]
      have h5 : {ω | ∀ s < t, ω ∉ D s}ᶜ ∩ R t ⊆ {ω | ∃ s ≤ t, ω ∈ D s} ∩ R t := by
        rintro ω' ⟨h6, h7⟩
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at h6
        push Not at h6
        obtain ⟨s, hs, hDs⟩ := h6
        exact ⟨⟨s, hs.le, hDs⟩, h7⟩
      exact Set.indicator_le_indicator_of_subset h5 (fun _ => zero_le) ω
  have hround : ∀ t, μ (H t ∩ R t) ≤ ENNReal.ofReal r * μ (D t ∩ ({ω | ∀ s < t, ω ∉ D s} ∩ R t)) +
      ∫⁻ ω, ({ω | ∃ s ≤ t, ω ∈ D s} ∩ R t).indicator (fun ω => ENNReal.ofReal (g t ω)) ω ∂μ := by
    intro t
    have h4 : H t ∩ R t ⊆ (H t ∩ (D t)ᶜ ∩ ({ω | ∀ s < t, ω ∉ D s} ∩ R t)) ∪
        ((H t ∩ D t ∩ ({ω | ∀ s < t, ω ∉ D s} ∩ R t)) ∪ H t ∩ ({ω | ∀ s < t, ω ∉ D s}ᶜ ∩ R t)) := by
      rintro ω ⟨h5, h6⟩
      by_cases h7 : ω ∈ {ω | ∀ s < t, ω ∉ D s}
      · by_cases h8 : ω ∈ D t
        · exact Or.inr (Or.inl ⟨⟨h5, h8⟩, h7, h6⟩)
        · exact Or.inl ⟨⟨h5, h8⟩, h7, h6⟩
      · exact Or.inr (Or.inr ⟨h5, h7, h6⟩)
    refine (measure_mono h4).trans ((measure_union_le _ _).trans (add_le_add (h1 t) ?_))
    refine (measure_union_le _ _).trans ((add_le_add (h2 t) (h3 t)).trans ?_)
    rw [← lintegral_add_right _ ((hgm t).indicator (F.le t _ (hK' t)))]
    exact lintegral_mono (hexp t)
  have hstops : ∑' t, μ (D t ∩ ({ω | ∀ s < t, ω ∉ D s} ∩ R t)) ≤ 1 := by
    have h4 := BlindRace.stops_le_starts (μ := μ) F D hD 1
    rw [Nat.cast_one] at h4
    refine (_root_.tsum_le_tsum fun t => measure_mono ?_).trans h4
    rintro ω ⟨h5, h6, -⟩
    refine ⟨h5, ?_⟩
    rw [Set.mem_ofPred_eq, Nat.lt_one_iff, BlindRace.stopsBefore_eq_zero]
    exact h6
  have h0 : {ω | ∃ t, ω ∈ H t ∧ ω ∈ R t} = ⋃ t, H t ∩ R t := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
  rw [h0]
  refine (measure_iUnion_le _).trans ((_root_.tsum_le_tsum hround).trans ?_)
  rw [_root_.tsum_add, ENNReal.tsum_mul_left,
    ← lintegral_tsum fun t => ((hgm t).indicator (hem t)).aemeasurable]
  exact add_le_add ((mul_le_mul_right hstops _).trans (by rw [mul_one])) le_rfl

/-! ### 4. What is drawn once a round -/

/-- (helper) A conditional chance is that with a second event plus that without it. -/
theorem cond_split {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (W D : Set Ω)
    (hW : MeasurableSet W) (hD : MeasurableSet D) :
    ∀ᵐ ω ∂μ, (μ⟦W|m⟧) ω = (μ⟦D ∩ W|m⟧) ω + (μ⟦W ∩ Dᶜ|m⟧) ω := by
  have h1 : W.indicator (fun _ => (1 : ℝ)) = (D ∩ W).indicator (fun _ => (1 : ℝ)) +
      (W ∩ Dᶜ).indicator fun _ => (1 : ℝ) := by
    ext ω
    by_cases h2 : ω ∈ W <;> by_cases h3 : ω ∈ D <;> simp [h2, h3]
  have h2 := condExp_add (μ := μ) (m := m) ((integrable_const (1 : ℝ)).indicator (hD.inter hW))
    ((integrable_const (1 : ℝ)).indicator (hW.inter hD.compl))
  rw [← h1] at h2
  exact h2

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
  refine BlindRace.race_starts F D H hD hH r hr M fun t => ?_
  have hDm : MeasurableSet (D t) := F.le _ _ (hD t)
  filter_upwards [hfind t, hharm t, cond_split (m := F t) (μ := μ) (W t) (D t) (hW t) hDm,
    cond_split (m := F t) (μ := μ) (D t) (W t) hDm (hW t), BlindRace.cond_nonneg (m := F t) (μ := μ) (W t),
    BlindRace.cond_nonneg (m := F t) (μ := μ) (D t ∩ (W t)ᶜ)] with ω h1 h2 h3 h4 h5 h6 hM
  rw [Set.inter_comm (W t) (D t)] at h4
  have h7 : (μ⟦W t ∩ (D t)ᶜ|F t⟧) ω ≤ (1 - κ t ω) * (μ⟦W t|F t⟧) ω := by linarith [h1 hM]
  calc (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g t ω * ((1 - κ t ω) * (μ⟦W t|F t⟧) ω) :=
        (h2 hM).trans (mul_le_mul_of_nonneg_left h7 (hg0 t ω))
    _ = g t ω * (1 - κ t ω) * (μ⟦W t|F t⟧) ω := by ring
    _ ≤ r * κ t ω * (μ⟦W t|F t⟧) ω := mul_le_mul_of_nonneg_right (hgr t ω) h5
    _ = r * (κ t ω * (μ⟦W t|F t⟧) ω) := by ring
    _ ≤ r * (μ⟦D t|F t⟧) ω := mul_le_mul_of_nonneg_left (by linarith [h1 hM]) hr

/-- **The charge `g (1 − κ) / κ` a start.** As `shared_state_starts`, with one `g` and one `κ > 0` for every round. -/
theorem shared_state_charge [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (D H W : ℕ → Set Ω)
    (hD : ∀ t, MeasurableSet[F (t + 1)] (D t)) (hH : ∀ t, MeasurableSet (H t)) (hW : ∀ t, MeasurableSet (W t))
    (g κ : ℝ) (hg0 : 0 ≤ g) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (M : ℕ)
    (hfind : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M → κ * (μ⟦W t|F t⟧) ω ≤ (μ⟦D t ∩ W t|F t⟧) ω)
    (hharm : ∀ t, ∀ᵐ ω ∂μ, BlindRace.stopsBefore D t ω < M →
      (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g * (μ⟦W t ∩ (D t)ᶜ|F t⟧) ω) :
    μ {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ BlindRace.stopsBefore D t ω < M} ≤ ENNReal.ofReal (M * (g * (1 - κ) / κ)) := by
  exact shared_state_starts F D H W hD hH hW (fun _ _ => g) (fun _ _ => κ) (fun _ _ => hg0) _
    (div_nonneg (mul_nonneg hg0 (by linarith)) hκ0.le) (fun _ _ => (div_mul_cancel₀ _ hκ0.ne').ge) M hfind hharm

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
  have hDm : ∀ t, MeasurableSet (D t) := fun t => F.le _ _ (hD t)
  have hJ : ∀ t, MeasurableSet[F t] {ω | BlindRace.stopsBefore D t ω < M} := fun t =>
    BlindRace.measurable_stopsBefore F D hD t measurableSet_Iio
  have h1 : ∀ t, μ (H t ∩ (D t)ᶜ ∩ {ω | BlindRace.stopsBefore D t ω < M}) ≤
      ENNReal.ofReal r * μ (D (t + 1) ∩ {ω | BlindRace.stopsBefore D (t + 1) ω < M}) := by
    intro t
    have h2 := round_charge (μ := μ) (F.le t) (H t ∩ (D t)ᶜ) (W t ∩ (D t)ᶜ) _ ((hH t).inter (hDm t).compl)
      ((F.le _ _ (hW t)).inter (hDm t).compl) (hJ t) (g t) (fun _ => 0) (hg t) (by
        filter_upwards [hharm t] with ω h3 h4; rw [add_zero]; exact h3 h4)
    simp only [ENNReal.ofReal_zero, Set.indicator_zero, lintegral_zero, add_zero] at h2
    -- the next round's tests find the state that this round's work met
    set K := W t ∩ {ω | BlindRace.stopsBefore D (t + 1) ω < M} with hK
    have hKm : MeasurableSet[F (t + 1)] K := (hW t).inter (hJ (t + 1))
    have hsub : ∀ ω ∈ W t ∩ (D t)ᶜ ∩ {ω | BlindRace.stopsBefore D t ω < M}, ω ∈ K := by
      rintro ω ⟨⟨h5, h6⟩, h7⟩
      refine ⟨h5, ?_⟩
      rw [Set.mem_ofPred_eq, BlindRace.stopsBefore_succ, Set.indicator_of_notMem h6, add_zero]
      exact h7
    have h3 : ∫⁻ ω, (W t ∩ (D t)ᶜ ∩ {ω | BlindRace.stopsBefore D t ω < M}).indicator
        (fun ω => ENNReal.ofReal (g t ω)) ω ∂μ ≤
        ∫⁻ ω in K, ENNReal.ofReal r * (μ⁻[(D (t + 1)).indicator 1|F (t + 1)]) ω ∂μ := by
      rw [← lintegral_indicator (F.le _ _ hKm)]
      refine lintegral_mono_ae ?_
      filter_upwards [hfind t, LedgerSpace.cond_ennreal (μ := μ) (m := F (t + 1)) (D (t + 1)) (hDm (t + 1))]
        with ω h4 h5
      by_cases h6 : ω ∈ W t ∩ (D t)ᶜ ∩ {ω | BlindRace.stopsBefore D t ω < M}
      · have h7 := hsub ω h6
        rw [Set.indicator_of_mem h6, Set.indicator_of_mem h7, h5, ← ENNReal.ofReal_mul hr]
        exact ENNReal.ofReal_le_ofReal ((hgr t ω).trans (mul_le_mul_of_nonneg_left (h4 h7.1 h7.2) hr))
      · rw [Set.indicator_of_notMem h6]; exact zero_le
    refine h2.trans (h3.trans ?_)
    rw [lintegral_const_mul _ (measurable_condLExp' _ μ _), setLIntegral_condLExp (F.le (t + 1)) μ _ hKm,
      lintegral_indicator_one (hDm (t + 1)), Measure.restrict_apply (hDm (t + 1))]
    exact mul_le_mul_right (measure_mono (Set.inter_subset_inter_right _ Set.inter_subset_right)) _
  have h0 : {ω | ∃ t, ω ∈ H t ∧ ω ∉ D t ∧ BlindRace.stopsBefore D t ω < M} =
      ⋃ t, H t ∩ (D t)ᶜ ∩ {ω | BlindRace.stopsBefore D t ω < M} := by
    ext ω; simp [and_assoc]
  rw [h0]
  refine (measure_iUnion_le _).trans ((_root_.tsum_le_tsum h1).trans ?_)
  rw [ENNReal.tsum_mul_left, mul_comm (M : ℝ) r, ENNReal.ofReal_mul hr, ENNReal.ofReal_natCast]
  refine mul_le_mul_right (le_trans ?_ (BlindRace.stops_le_starts (μ := μ) F D hD M)) _
  exact _root_.tsum_comp_le_tsum_of_injective (add_left_injective 1)
    fun t => μ (D t ∩ {ω | BlindRace.stopsBefore D t ω < M})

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
  have hDm : ∀ t, MeasurableSet (D t) := fun t => F.le _ _ (hD t)
  have hQm : ∀ t, MeasurableSet (Q t) := fun t => F.le _ _ (hQ t)
  -- `Q t` is known: on it, nothing outside it has a chance; off it, the part outside has the whole chance
  have hout : ∀ t (E : Set Ω), MeasurableSet E → ∀ᵐ ω ∂μ,
      (μ⟦E ∩ (D t ∪ Q t)ᶜ|F t⟧) ω = (Q t)ᶜ.indicator (μ⟦E ∩ (D t)ᶜ|F t⟧) ω := by
    intro t E hE
    have h1 : (E ∩ (D t ∪ Q t)ᶜ).indicator (fun _ => (1 : ℝ)) =
        (Q t)ᶜ.indicator ((E ∩ (D t)ᶜ).indicator fun _ => (1 : ℝ)) := by
      rw [Set.indicator_indicator]
      congr 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, not_or]
      tauto
    have h2 := condExp_indicator (μ := μ) (m := F t)
      ((integrable_const (1 : ℝ)).indicator (hE.inter (hDm t).compl)) (hQ t).compl
    rw [← h1] at h2
    exact h2
  have h1 := lasting_state_charges (μ := μ) F (fun t => D t ∪ Q t) (fun t => H t ∩ (Q t)ᶜ) W
    (fun t => (hD t).union (F.mono (Nat.le_succ t) _ (hQ t))) hW (fun t => (hH t).inter (F.le _ _ (hQ t)).compl)
    (fun t => (Q t)ᶜ.indicator (g t)) κ (fun t => (hg t).indicator (hQ t).compl) r hr (fun t ω => ?_) M
    (fun t => ?_) fun t => ?_
  · refine (measure_mono ?_).trans h1
    rintro ω ⟨t, h2, h3, h4, h5⟩
    exact ⟨t, ⟨h2, h4⟩, fun h => h.elim h3 h4, h5⟩
  · by_cases h2 : ω ∈ (Q t)ᶜ
    · rw [Set.indicator_of_mem h2]; exact hgr t ω
    · rw [Set.indicator_of_notMem h2]
      exact mul_nonneg hr (hκ (t + 1) ω).1
  · have h2 : H t ∩ (Q t)ᶜ ∩ (D t ∪ Q t)ᶜ = H t ∩ (D t ∪ Q t)ᶜ := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, not_or]; tauto
    rw [h2]
    filter_upwards [hout t (H t) (hH t), hout t (W t) (F.le _ _ (hW t)), hharm t] with ω h3 h4 h5 h6
    rw [h3, h4]
    by_cases h7 : ω ∈ (Q t)ᶜ
    · rw [Set.indicator_of_mem h7, Set.indicator_of_mem h7, Set.indicator_of_mem h7]
      exact h5 h7 h6
    · rw [Set.indicator_of_notMem h7, Set.indicator_of_notMem h7, zero_mul]
  · have hint : ∀ E : Set Ω, MeasurableSet E → Integrable (E.indicator fun _ => (1 : ℝ)) μ := fun E hE =>
      (integrable_const (1 : ℝ)).indicator hE
    have hmono : ∀ A B : Set Ω, A ⊆ B → A.indicator (fun _ => (1 : ℝ)) ≤ᵐ[μ] B.indicator fun _ => (1 : ℝ) :=
      fun A B hAB => Eventually.of_forall fun ω =>
        Set.indicator_le_indicator_of_subset hAB (fun _ => zero_le_one) ω
    have h2 := condExp_mono (m := F (t + 1)) (hint _ (hDm (t + 1))) (hint _ ((hDm (t + 1)).union (hQm (t + 1))))
      (hmono _ _ Set.subset_union_left)
    have h3 := condExp_mono (m := F (t + 1)) (hint _ (hQm (t + 1))) (hint _ ((hDm (t + 1)).union (hQm (t + 1))))
      (hmono _ _ Set.subset_union_right)
    rw [condExp_of_stronglyMeasurable (F.le (t + 1)) (stronglyMeasurable_const.indicator (hQ (t + 1)))
      (hint _ (hQm (t + 1)))] at h3
    filter_upwards [h2, h3, hfind t] with ω h4 h5 h6 h7 h8
    by_cases h9 : ω ∈ Q (t + 1)
    · rw [Set.indicator_of_mem h9] at h5
      exact (hκ (t + 1) ω).2.trans h5
    · exact (h6 h7 h9 h8).trans h4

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
  have h1 := shared_state_starts F D H₁ W₁ hD hH₁ hW₁ g₁ κ₁ hg₁ r₁ hr₁ hgr₁ M hfind₁ hharm₁
  have h2 := lasting_state_charges F D H₂ W₂ hD hW₂ hH₂ g₂ κ₂ hg₂ r₂ hr₂ hgr₂ M hharm₂ hfind₂
  rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h1 h2))
  rintro ω ⟨t, h3 | h3, h4⟩
  · exact Or.inl ⟨t, h3, h4⟩
  · exact Or.inr ⟨t, h3, h4⟩

/-! ### 5. Tests less often blind than the work -/

omit mΩ in
/-- (helper) With no delay every find ends a start. -/
theorem no_delay (D : ℕ → Set Ω) : endsStart D 0 = D ∧ (∀ t, noneWaiting D 0 t = Set.univ) ∧
    (∀ t, exposed D 0 t = ∅) ∧ ∀ t ω, ended D 0 t ω = BlindRace.stopsBefore D t ω := by
  have h1 : ∀ t, noneWaiting D 0 t = Set.univ := fun t =>
    Set.eq_univ_of_forall fun ω s hs hl => absurd hl (by omega)
  have h2 : endsStart D 0 = D := funext fun t => by rw [endsStart_eq, h1 t, Set.inter_univ]
  refine ⟨h2, h1, fun t => Set.eq_empty_of_forall_notMem fun ω ⟨s, hs, hl, _⟩ => by omega, fun t ω => ?_⟩
  rw [ended_at_find D 0 t ω (by rw [h1 t]; exact Set.mem_univ ω), h2]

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
  obtain ⟨-, h1, h2, h3⟩ := no_delay D
  have h4 := late_grading_with_gap F D H hD hH r hr 0 M a (fun _ _ => 0) ha (fun _ => measurable_const)
    (fun t => by filter_upwards [h t] with ω h5 h6 _; rw [h3] at h6; exact h5 h6)
    (fun t => Eventually.of_forall fun ω hl => absurd hl (by omega))
    fun t => Eventually.of_forall fun ω _ h5 => absurd (by rw [h1 t]; exact Set.mem_univ ω) h5
  simp only [h1, h2, h3, Set.univ_inter, Set.empty_inter, Set.indicator_empty, tsum_zero, lintegral_zero,
    add_zero] at h4
  refine le_trans (measure_mono ?_) h4
  rintro ω ⟨t, h5, h6, h7⟩
  exact ⟨t, h5, h7, fun _ => h6⟩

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
  refine race_plus_gap F D H hD hH r hr M (fun t ω => g t ω * Δ t ω) (fun t => (hgm t).mul (hΔm t)) fun t => ?_
  filter_upwards [hdraws t, hharm t, BlindRace.cond_nonneg (m := F t) (μ := μ) (D t)ᶜ,
    BlindRace.cond_nonneg (m := F t) (μ := μ) (D t),
    BlindRace.cond_compl (μ := μ) (F.le t) (D t) (F.le _ _ (hD t))] with ω h1 h2 h3 h4 h5 hω
  have h6 := BlindRace.round_ratio (B t ω) (x t ω) (κ t ω) (g t ω) r ((μ⟦(D t)ᶜ|F t⟧) ω) _ (hx t ω) (hκ t ω)
    (hκx t ω) hr (hgr t ω) h3 (h1 hω) le_rfl
  have h7 : g t ω * Δ t ω * (μ⟦(D t)ᶜ|F t⟧) ω ≤ g t ω * Δ t ω :=
    mul_le_of_le_one_right (h0 t ω) (by linarith)
  have h8 := h2 hω
  rw [h5]
  calc (μ⟦H t ∩ (D t)ᶜ|F t⟧) ω ≤ g t ω * x t ω * (μ⟦(D t)ᶜ|F t⟧) ω + g t ω * Δ t ω * (μ⟦(D t)ᶜ|F t⟧) ω := by
        linarith [h8]
    _ ≤ _ := add_le_add h6 h7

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
  refine race_plus_gap F D H hD hH r hr M (fun t ω => g t ω * Δ t ω) (fun t => (hgm t).mul (hΔm t)) fun t => ?_
  filter_upwards [hfind t, hharm t] with ω h1 h2 hω
  have h3 : g t ω * x t ω ≤ r * (κ t ω * x t ω) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hgr t ω) (hx t ω)
  have h4 := mul_le_mul_of_nonneg_left (h1 hω) hr
  linarith [h2 hω]

end Starts

end Veil.LateGrading
