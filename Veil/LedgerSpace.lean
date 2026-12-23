/-
veil: release 57, the ledger on any probability space (Theorem 5.1, Proposition 11.15(c) and (d)), and tests that all
come back clean. PROOFS, 23 December 2026.
The statements are those of statements/LedgerSpace_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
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
  have h := condLExp_ofReal (μ := μ) m ((integrable_const (1 : ℝ)).indicator hE)
    (Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have h1 : (fun ω => ENNReal.ofReal (E.indicator (fun _ => (1 : ℝ)) ω)) = E.indicator 1 := by
    funext ω; by_cases h2 : ω ∈ E <;> simp [h2]
  rwa [h1] at h

/-- (helper) The tower rule in `[0, ∞]`. -/
theorem cond_tower {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m')
    (hm' : m' ≤ mΩ) (f : Ω → ℝ≥0∞) : μ⁻[μ⁻[f|m']|m] =ᵐ[μ] μ⁻[f|m] := by
  refine ae_eq_condLExp (hm.trans hm') μ f (measurable_condLExp m μ _) fun s hs => ?_
  rw [setLIntegral_condLExp (hm.trans hm') μ _ hs, setLIntegral_condLExp hm' μ f (hm _ hs)]

/-- (helper) An event of the past passes through the conditional expectation in `[0, ∞]`. -/
theorem cond_on_event {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (J : Set Ω) (hJ : MeasurableSet[m] J) (f : Ω → ℝ≥0∞) : μ⁻[J.indicator f|m] =ᵐ[μ] J.indicator μ⁻[f|m] := by
  refine (ae_eq_condLExp hm μ _ ((measurable_condLExp m μ f).indicator hJ) fun s hs => ?_).symm
  rw [lintegral_indicator (hm _ hJ), lintegral_indicator (hm _ hJ), Measure.restrict_restrict (hm _ hJ),
    setLIntegral_condLExp hm μ f (hJ.inter hs)]

/-! ### 1. The ledger (Theorem 5.1) -/

/-- (definition) The allowance left at the opening of round `t`: `L₀` at the start, less the allotments of the rounds
before `t`. So `L (t + 1) = L t − a t` on every path, as in Section 5 (`allowance_succ`). -/
def allowance (L₀ : ℝ) (a : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ := L₀ - ∑ i ∈ range t, a i ω

omit mΩ in
/-- (helper) Each round's allotment is debited and never returned. -/
theorem allowance_succ (L₀ : ℝ) (a : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    allowance L₀ a (t + 1) ω = allowance L₀ a t ω - a t ω := by
  simp only [allowance, sum_range_succ]; ring

omit mΩ in
/-- (helper) Spend, in the two ways of saying it: the allotment is at most what is left, or the allotments so far, this
one included, add up to at most `L₀`. -/
theorem spend_iff (L₀ : ℝ) (a : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) :
    a t ω ≤ allowance L₀ a t ω ↔ ∑ i ∈ range (t + 1), a i ω ≤ L₀ := by
  simp only [allowance, sum_range_succ]; constructor <;> intro h <;> linarith

omit mΩ in
/-- (helper) On every path the allotments from round `s` on, counted while the certificates hold, add up to at most the
allowance left at round `s`, and to nothing if the certificates have failed by then. -/
theorem spent_le_left (G : ℕ → Set Ω) (hanti : Antitone G) (a : ℕ → Ω → ℝ) (L₀ : ℝ) (ω : Ω) (ha0 : ∀ t, 0 ≤ a t ω)
    (hspend : ∀ t, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) (s : ℕ) :
    ∑' i, (G (s + i)).indicator (fun ω => ENNReal.ofReal (a (s + i) ω)) ω ≤
      (G s).indicator (fun ω => ENNReal.ofReal (allowance L₀ a s ω)) ω := by
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    by_cases h : ω ∈ G s
    · have h1 := ih (s + 1)
      simp only [add_zero, Set.indicator_of_mem h]
      have h2 : ∑ i ∈ range n, (G (s + (i + 1))).indicator (fun ω => ENNReal.ofReal (a (s + (i + 1)) ω)) ω ≤
          ENNReal.ofReal (allowance L₀ a s ω - a s ω) := by
        rw [← allowance_succ]
        refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (h1.trans (Set.indicator_le_self _ _ _))
        rw [show s + (i + 1) = s + 1 + i by ring]
      calc _ ≤ ENNReal.ofReal (allowance L₀ a s ω - a s ω) + ENNReal.ofReal (a s ω) := add_le_add h2 le_rfl
        _ = ENNReal.ofReal (allowance L₀ a s ω) := by
          rw [← ENNReal.ofReal_add (by linarith [hspend s h]) (ha0 s)]; congr 1; ring
    · have h1 : ∀ i, ω ∉ G (s + i) := fun i hi => h (hanti (Nat.le_add_right s i) hi)
      rw [Set.indicator_of_notMem h, nonpos_iff_eq_zero, add_eq_zero]
      exact ⟨sum_eq_zero fun i _ => Set.indicator_of_notMem (h1 _) _, Set.indicator_of_notMem (h1 _) _⟩

/-- (helper) The ledger given the history at round `s`, in `[0, ∞]`: `N` is an event that holds wherever a round
counted opens with the certificates failed. -/
theorem ledger_core [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω) (hS : ∀ t, MeasurableSet (S t))
    (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (a : ℕ → Ω → ℝ) (ha : ∀ t, Measurable[F t] (a t))
    (ha0 : ∀ t ω, 0 ≤ a t ω) (L₀ : ℝ) (hcover : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦S (t + 1)|F t⟧) ω ≤ a t ω)
    (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) (s : ℕ) (H N : Set Ω) (hN : MeasurableSet N)
    (hH : ∀ ω ∈ H, ω ∈ N ∨ ∃ i, ω ∈ S (s + i + 1) ∩ G (s + i)) :
    μ⁻[H.indicator 1|F s] ≤ᵐ[μ] fun ω => μ⁻[N.indicator 1|F s] ω +
      (G s).indicator (fun ω => ENNReal.ofReal (allowance L₀ a s ω)) ω := by
  set f : ℕ → Ω → ℝ≥0∞ := fun i => (S (s + i + 1) ∩ G (s + i)).indicator 1 with hf
  set A : ℕ → Ω → ℝ≥0∞ := fun i => (G (s + i)).indicator fun ω => ENNReal.ofReal (a (s + i) ω) with hA
  have hGm : ∀ t, MeasurableSet (G t) := fun t => F.le t _ (hG t)
  have hfm : ∀ i, Measurable (f i) := fun i => measurable_one.indicator ((hS _).inter (hGm _))
  have hAm : ∀ i, Measurable (A i) := fun i => (((ha _).mono (F.le _) le_rfl).ennreal_ofReal).indicator (hGm _)
  have hNm : Measurable (N.indicator (1 : Ω → ℝ≥0∞)) := measurable_one.indicator hN
  have hpoint : H.indicator 1 ≤ᵐ[μ] N.indicator (1 : Ω → ℝ≥0∞) + ∑' i, f i := by
    refine Eventually.of_forall fun ω => ?_
    by_cases h : ω ∈ H
    · rw [Set.indicator_of_mem h, Pi.add_apply, ENNReal.tsum_apply]
      rcases hH ω h with h1 | ⟨i, h1⟩
      · rw [Set.indicator_of_mem h1]; exact le_self_add
      · refine le_trans ?_ (le_add_left (_root_.le_tsum (fun i => f i ω) i))
        simp only [hf, Set.indicator_of_mem h1]; exact le_rfl
    · rw [Set.indicator_of_notMem h]; exact zero_le
  -- each round, given its own past
  have hround : ∀ i, μ⁻[f i|F (s + i)] ≤ᵐ[μ] A i := by
    intro i
    have h1 : f i = (G (s + i)).indicator ((S (s + i + 1)).indicator 1) := by
      simp only [hf]; rw [Set.indicator_indicator, Set.inter_comm]
    rw [h1]
    filter_upwards [cond_on_event (μ := μ) (F.le (s + i)) (G (s + i)) (hG _) ((S (s + i + 1)).indicator 1),
      cond_ennreal (μ := μ) (m := F (s + i)) (S (s + i + 1)) (hS _), hcover (s + i)] with ω h2 h3 h4
    rw [h2]
    by_cases h5 : ω ∈ G (s + i)
    · simp only [hA, Set.indicator_of_mem h5]; rw [h3]; exact ENNReal.ofReal_le_ofReal (h4 h5)
    · rw [Set.indicator_of_notMem h5]; exact zero_le
  have hround' : ∀ i, μ⁻[f i|F s] ≤ᵐ[μ] μ⁻[A i|F s] := fun i =>
    (cond_tower (F.mono (Nat.le_add_right s i)) (F.le _) (f i)).symm.le.trans (condLExp_mono (hround i))
  have hAs : ∑' i, A i ≤ᵐ[μ] (G s).indicator fun ω => ENNReal.ofReal (allowance L₀ a s ω) := by
    filter_upwards [ae_all_iff.2 hspend] with ω h
    rw [ENNReal.tsum_apply]
    exact spent_le_left G hanti a L₀ ω (fun t => ha0 t ω) h s
  have hLm : Measurable[F s] ((G s).indicator fun ω => ENNReal.ofReal (allowance L₀ a s ω)) := by
    refine Measurable.indicator (Measurable.ennreal_ofReal (measurable_const.sub ?_)) (hG s)
    exact Finset.measurable_sum _ fun i hi => (ha i).mono (F.mono (mem_range.1 hi).le) le_rfl
  have hL := condLExp_mono (mΩ := F s) hAs
  rw [condLExp_eq_self (F.le s) μ hLm] at hL
  filter_upwards [condLExp_mono (mΩ := F s) hpoint, condLExp_add_left (mΩ := F s) (P := μ) (∑' i, f i) hNm.aemeasurable,
    condLExp_tsum (mΩ := F s) (P := μ) fun i => (hfm i).aemeasurable,
    condLExp_tsum (mΩ := F s) (P := μ) fun i => (hAm i).aemeasurable, ae_all_iff.2 hround', hL]
    with ω h1 h2 h3 h4 h5 h6
  refine h1.trans ?_
  rw [h2, Pi.add_apply]
  refine add_le_add le_rfl ?_
  rw [h3, ENNReal.tsum_apply]
  refine (_root_.tsum_le_tsum h5).trans ?_
  rwa [h4, ENNReal.tsum_apply] at h6

/-- (helper) From the history at the start to the start. -/
theorem ledger_start [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H N J : Set Ω) (hH : MeasurableSet H)
    (hN : MeasurableSet N) (a : ℕ → Ω → ℝ) (L₀ : ℝ) (h : μ⁻[H.indicator 1|F 0] ≤ᵐ[μ] fun ω =>
      μ⁻[N.indicator 1|F 0] ω + J.indicator (fun ω => ENNReal.ofReal (allowance L₀ a 0 ω)) ω) :
    μ H ≤ μ N + ENNReal.ofReal L₀ := by
  have h1 := lintegral_mono_ae h
  rw [lintegral_add_left (measurable_condLExp' (F 0) μ _), lintegral_condLExp (F.le 0), lintegral_condLExp (F.le 0),
    lintegral_indicator_one hH, lintegral_indicator_one hN] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  calc _ ≤ ∫⁻ _ω, ENNReal.ofReal L₀ ∂μ := lintegral_mono fun ω => by
        refine (Set.indicator_le_self _ _ _).trans (le_of_eq ?_)
        simp [allowance]
    _ = ENNReal.ofReal L₀ := by simp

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
  -- after round `T` nothing is counted
  set G' : ℕ → Set Ω := fun t => {ω | t < T ∧ ω ∈ G t} with hG'
  have hGm : ∀ t, MeasurableSet[F t] (G' t) := fun t => by
    by_cases h : t < T
    · simpa [hG', h] using hG t
    · simp [hG', h]
  have hanti' : Antitone G' := fun s t hst ω hω => ⟨lt_of_le_of_lt hst hω.1, hanti hst hω.2⟩
  refine ledger_start F _ _ (G' 0) (Finset.measurableSet_biUnion _ fun t _ => hS _) (F.le _ _ (hG T)).compl a L₀
    (ledger_core F S G' hS hGm hanti' a ha ha0 L₀ (fun t => ?_) (fun t => ?_) 0 _ _ (F.le _ _ (hG T)).compl ?_)
  · by_cases h : t < T
    · filter_upwards [hcover t h] with ω h1 h2 using h1 h2.2
    · exact Eventually.of_forall fun ω h1 => absurd h1.1 h
  · by_cases h : t < T
    · filter_upwards [hspend t h] with ω h1 h2 using h1 h2.2
    · exact Eventually.of_forall fun ω h1 => absurd h1.1 h
  · intro ω hω
    simp only [Set.mem_iUnion, mem_range, exists_prop] at hω
    obtain ⟨t, ht, h1⟩ := hω
    by_cases h2 : ω ∈ G t
    · exact Or.inr ⟨t, by rw [zero_add]; exact ⟨h1, ht, h2⟩⟩
    · exact Or.inl fun h3 => h2 (hanti ht.le h3)

/-- **Theorem 5.1 for all time, on any probability space.** If cover and spend hold in every round that opens with the
certificates holding, the chance that a severe harm ever comes is at most the chance that the certificates ever fail,
plus `L₀`. -/
theorem ledger_space_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω)
    (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (a : ℕ → Ω → ℝ)
    (ha : ∀ t, Measurable[F t] (a t)) (ha0 : ∀ t ω, 0 ≤ a t ω) (L₀ : ℝ)
    (hcover : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦S (t + 1)|F t⟧) ω ≤ a t ω)
    (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) :
    μ (⋃ t, S (t + 1)) ≤ μ (⋃ t, (G t)ᶜ) + ENNReal.ofReal L₀ := by
  have hN : MeasurableSet (⋃ t, (G t)ᶜ) := MeasurableSet.iUnion fun t => (F.le _ _ (hG t)).compl
  refine ledger_start F _ _ (G 0) (MeasurableSet.iUnion fun t => hS _) hN a L₀
    (ledger_core F S G hS hG hanti a ha ha0 L₀ hcover hspend 0 _ _ hN ?_)
  intro ω hω
  obtain ⟨t, h1⟩ := Set.mem_iUnion.1 hω
  by_cases h2 : ω ∈ G t
  · exact Or.inr ⟨t, by rw [zero_add]; exact ⟨h1, h2⟩⟩
  · exact Or.inl (Set.mem_iUnion.2 ⟨t, h2⟩)

/-- (helper) From `[0, ∞]` back to real chances, where the certificates hold at round `s`. -/
theorem ledger_real [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω) (a : ℕ → Ω → ℝ)
    (ha0 : ∀ t ω, 0 ≤ a t ω) (L₀ : ℝ) (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) (s : ℕ)
    (H N : Set Ω) (hH : MeasurableSet H) (hN : MeasurableSet N) (h : μ⁻[H.indicator 1|F s] ≤ᵐ[μ] fun ω =>
      μ⁻[N.indicator 1|F s] ω + (G s).indicator (fun ω => ENNReal.ofReal (allowance L₀ a s ω)) ω) :
    ∀ᵐ ω ∂μ, ω ∈ G s → (μ⟦H|F s⟧) ω ≤ (μ⟦N|F s⟧) ω + allowance L₀ a s ω := by
  filter_upwards [h, cond_ennreal (μ := μ) (m := F s) H hH, cond_ennreal (μ := μ) (m := F s) N hN, hspend s,
    BlindRace.cond_nonneg (m := F s) (μ := μ) N] with ω h1 h2 h3 h4 h5 h6
  have h7 : 0 ≤ allowance L₀ a s ω := (ha0 s ω).trans (h4 h6)
  rw [h2, h3, Set.indicator_of_mem h6, ← ENNReal.ofReal_add h5 h7] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg h5 h7)).1 h1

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
  have hN : MeasurableSet (G (s + n))ᶜ := (F.le _ _ (hG _)).compl
  refine ledger_real F G a ha0 L₀ hspend s _ _ (Finset.measurableSet_biUnion _ fun t _ => hS _) hN
    (ledger_core F S G hS hG hanti a ha ha0 L₀ hcover hspend s _ _ hN ?_)
  intro ω hω
  simp only [Set.mem_iUnion, mem_range, exists_prop] at hω
  obtain ⟨i, hi, h1⟩ := hω
  by_cases h2 : ω ∈ G (s + i)
  · exact Or.inr ⟨i, h1, h2⟩
  · exact Or.inl fun h3 => h2 (hanti (by omega) h3)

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
  have hN : MeasurableSet (⋃ t, (G t)ᶜ) := MeasurableSet.iUnion fun t => (F.le _ _ (hG t)).compl
  refine ledger_real F G a ha0 L₀ hspend s _ _ (MeasurableSet.iUnion fun t => hS _) hN
    (ledger_core F S G hS hG hanti a ha ha0 L₀ hcover hspend s _ _ hN ?_)
  intro ω hω
  obtain ⟨i, h1⟩ := Set.mem_iUnion.1 hω
  by_cases h2 : ω ∈ G (s + i)
  · exact Or.inr ⟨i, h1, h2⟩
  · exact Or.inl (Set.mem_iUnion.2 ⟨s + i, h2⟩)

/-- (helper) An event whose conditional chance is at most `c` on an event `J` of the past meets `J` with chance at most
`c` times that of `J`. -/
theorem inter_le_of_bound {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J) (c : ℝ)
    (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω ≤ c) : μ (E ∩ J) ≤ ENNReal.ofReal c * μ J := by
  have hJ' : MeasurableSet J := hm _ hJ
  rw [← Measure.restrict_apply hE, ← lintegral_indicator_one hE, ← setLIntegral_condLExp hm μ _ hJ,
    ← setLIntegral_const]
  refine lintegral_mono_ae ((ae_restrict_iff' hJ').2 ?_)
  filter_upwards [cond_ennreal (μ := μ) (m := m) E hE, h] with ω h1 h2 h3
  rw [h1]; exact ENNReal.ofReal_le_ofReal (h2 h3)

/-- (helper) Certificates that hold at the start and fail in round `t` with chance at most `δ t`, given the history,
have failed by round `T` with chance at most `δ 0 + … + δ (T − 1)`. -/
theorem fail_le_sum [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet[F t] (G t))
    (hstart : ∀ᵐ ω ∂μ, ω ∈ G 0) (δ : ℕ → ℝ) (T : ℕ)
    (hfail : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦(G (t + 1))ᶜ|F t⟧) ω ≤ δ t) :
    μ (G T)ᶜ ≤ ∑ t ∈ range T, ENNReal.ofReal (δ t) := by
  induction T with
  | zero => simpa [ae_iff, Set.compl_def] using hstart
  | succ T ih =>
    rw [sum_range_succ]
    have h1 : (G (T + 1))ᶜ ⊆ (G T)ᶜ ∪ ((G (T + 1))ᶜ ∩ G T) := by
      intro ω hω
      by_cases h : ω ∈ G T
      · exact Or.inr ⟨hω, h⟩
      · exact Or.inl h
    refine (measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add (ih fun t ht => hfail t (by omega)) ?_))
    refine (inter_le_of_bound (F.le T) _ _ (F.le _ _ (hG _)).compl (hG T) (δ T) (hfail T (by omega))).trans ?_
    exact (mul_le_mul_right prob_le_one _).trans (by rw [mul_one])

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
  rw [ENNReal.ofReal_add (sum_nonneg fun t _ => hδ t) hL₀, ENNReal.ofReal_sum_of_nonneg fun t _ => hδ t]
  exact (ledger_space F S G hS hG hanti a ha ha0 L₀ T hcover hspend).trans
    (add_le_add (fail_le_sum F G hG hstart δ T hfail) le_rfl)

/-- **Theorem 5.1, the failures charged round by round, for all time.** For all time the `δ t` must have a finite sum.
-/
theorem ledger_space_total_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω)
    (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (a : ℕ → Ω → ℝ)
    (ha : ∀ t, Measurable[F t] (a t)) (ha0 : ∀ t ω, 0 ≤ a t ω) (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (hcover : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦S (t + 1)|F t⟧) ω ≤ a t ω)
    (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance L₀ a t ω) (hstart : ∀ᵐ ω ∂μ, ω ∈ G 0) (δ : ℕ → ℝ)
    (hδ : ∀ t, 0 ≤ δ t) (hsum : Summable δ) (hfail : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦(G (t + 1))ᶜ|F t⟧) ω ≤ δ t) :
    μ (⋃ t, S (t + 1)) ≤ ENNReal.ofReal (∑' t, δ t + L₀) := by
  rw [ENNReal.ofReal_add (tsum_nonneg hδ) hL₀]
  refine (ledger_space_ever F S G hS hG hanti a ha ha0 L₀ hcover hspend).trans (add_le_add ?_ le_rfl)
  have hmono : Monotone fun t => (G t)ᶜ := fun s t hst => Set.compl_subset_compl.2 (hanti hst)
  rw [hmono.measure_iUnion]
  refine iSup_le fun T => (fail_le_sum F G hG hstart δ T fun t _ => hfail t).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => hδ t]
  exact ENNReal.ofReal_le_ofReal (hsum.sum_le_tsum _ fun t _ => hδ t)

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
  constructor
  · have h1 : ⋃ t, S (t + 1) ⊆ (⋃ t, (G t)ᶜ) ∪ ⋃ t, (S (t + 1) ∩ G t) := by
      intro ω hω
      obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hω
      by_cases h : ω ∈ G t
      · exact Or.inr (Set.mem_iUnion.2 ⟨t, ht, h⟩)
      · exact Or.inl (Set.mem_iUnion.2 ⟨t, h⟩)
    refine (measure_mono h1).trans ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_iUnion_le _).trans ?_)))
    rw [lintegral_tsum fun t => (((ha t).mono (hO t) le_rfl).ennreal_ofReal).aemeasurable]
    refine _root_.tsum_le_tsum fun t => ?_
    have hE : MeasurableSet (S (t + 1) ∩ G t) := (hS _).inter (hG t)
    rw [← lintegral_indicator_one hE, ← lintegral_condLExp (hO t)]
    refine lintegral_mono_ae ?_
    filter_upwards [cond_ennreal (μ := μ) (m := O t) _ hE, hcover t] with ω h2 h3
    rw [h2]; exact ENNReal.ofReal_le_ofReal h3
  · calc _ ≤ ∫⁻ _ω, ENNReal.ofReal L₀ ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_all_iff.2 hspend] with ω h
          refine ENNReal.tsum_le_of_sum_range_le fun T => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => ha0 t ω]
          exact ENNReal.ofReal_le_ofReal (h T)
      _ = ENNReal.ofReal L₀ := by simp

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
  rw [add_comm]
  exact ledger_space F (fun t => I (t - 1)) G (fun t => hI _) hG hanti a ha ha0 ε₂ T hcover hspend

/-- **A ledger of its own, for all time (Proposition 11.15(c), `T` unbounded).** One allowance `ε₂` for all time bounds
the chance that a serious injury through the bottleneck ever comes, with the chance that the certificates ever fail. -/
theorem class_ledger_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (I G : ℕ → Set Ω)
    (hI : ∀ t, MeasurableSet (I t)) (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (a : ℕ → Ω → ℝ)
    (ha : ∀ t, Measurable[F t] (a t)) (ha0 : ∀ t ω, 0 ≤ a t ω) (ε₂ : ℝ)
    (hcover : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⟦I t|F t⟧) ω ≤ a t ω)
    (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance ε₂ a t ω) :
    μ (⋃ t, I t) ≤ ENNReal.ofReal ε₂ + μ (⋃ t, (G t)ᶜ) := by
  rw [add_comm]
  exact ledger_space_ever F (fun t => I (t - 1)) G (fun t => hI _) hG hanti a ha ha0 ε₂ hcover hspend

/-- **Frequent injuries, for all time (Proposition 11.15(d), `T` unbounded).** As `injuries_ledger`, over all rounds. -/
theorem injuries_ledger_ever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (N : ℕ → Ω → ℝ≥0∞) (hN : ∀ t, Measurable (N t))
    (a : ℕ → Ω → ℝ) (ha0 : ∀ t ω, 0 ≤ a t ω) (ε₂ : ℝ)
    (hround : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ⁻[N t|F t]) ω ≤ ENNReal.ofReal (a t ω))
    (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → a t ω ≤ allowance ε₂ a t ω) :
    ∫⁻ ω, ∑' t, (G t).indicator (N t) ω ∂μ ≤ ENNReal.ofReal ε₂ := by
  have hGm : ∀ t, MeasurableSet (G t) := fun t => F.le t _ (hG t)
  rw [lintegral_tsum fun t => ((hN t).indicator (hGm t)).aemeasurable]
  calc ∑' t, ∫⁻ ω, (G t).indicator (N t) ω ∂μ = ∑' t, ∫⁻ ω, (G t).indicator (μ⁻[N t|F t]) ω ∂μ := by
        refine tsum_congr fun t => ?_
        rw [lintegral_indicator (hGm t), lintegral_indicator (hGm t), setLIntegral_condLExp (F.le t) μ _ (hG t)]
    _ = ∫⁻ ω, ∑' t, (G t).indicator (μ⁻[N t|F t]) ω ∂μ :=
        (lintegral_tsum fun t => ((measurable_condLExp' (F t) μ _).indicator (hGm t)).aemeasurable).symm
    _ ≤ ∫⁻ _ω, ENNReal.ofReal ε₂ ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_all_iff.2 hround, ae_all_iff.2 hspend] with ω h1 h2
        have h3 := spent_le_left G hanti a ε₂ ω (fun t => ha0 t ω) h2 0
        simp only [zero_add] at h3
        refine (_root_.tsum_le_tsum fun t => ?_).trans (h3.trans ((Set.indicator_le_self _ _ _).trans ?_))
        · by_cases h4 : ω ∈ G t
          · simp only [Set.indicator_of_mem h4]; exact h1 t h4
          · simp only [Set.indicator_of_notMem h4]; exact le_rfl
        · simp [allowance]
    _ = ENNReal.ofReal ε₂ := by simp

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
  set G' : ℕ → Set Ω := fun t => {ω | t < T ∧ ω ∈ G t} with hG'
  have hGm : ∀ t, MeasurableSet[F t] (G' t) := fun t => by
    by_cases h : t < T
    · simpa [hG', h] using hG t
    · simp [hG', h]
  have hanti' : Antitone G' := fun s t hst ω hω => ⟨lt_of_le_of_lt hst hω.1, hanti hst hω.2⟩
  refine le_trans (lintegral_mono fun ω => ?_) (injuries_ledger_ever F G' hGm hanti' N hN a ha0 ε₂ (fun t => ?_)
    fun t => ?_)
  · refine le_trans (le_of_eq (sum_congr rfl fun t ht => ?_)) (_root_.sum_le_tsum (range T))
    have h1 : G' t = G t := by ext ω; simp [hG', mem_range.1 ht]
    rw [h1]
  · by_cases h : t < T
    · filter_upwards [hround t h] with ω h1 h2 using h1 h2.2
    · exact Eventually.of_forall fun ω h1 => absurd h1.1 h
  · by_cases h : t < T
    · filter_upwards [hspend t h] with ω h1 h2 using h1 h2.2
    · exact Eventually.of_forall fun ω h1 => absurd h1.1 h

/-! ### 3. Tests one by one that all come back clean -/

/-- (helper) An event whose conditional chance is `c` on an event `J` of the past meets `J` with chance `c` times that
of `J`. -/
theorem inter_eq_of_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (E J : Set Ω) (hE : MeasurableSet E) (hJ : MeasurableSet[m] J) (c : ℝ)
    (h : ∀ᵐ ω ∂μ, ω ∈ J → (μ⟦E|m⟧) ω = c) : μ (E ∩ J) = ENNReal.ofReal c * μ J := by
  have hJ' : MeasurableSet J := hm _ hJ
  rw [← Measure.restrict_apply hE, ← lintegral_indicator_one hE, ← setLIntegral_condLExp hm μ _ hJ,
    ← setLIntegral_const]
  refine lintegral_congr_ae ((ae_restrict_iff' hJ').2 ?_)
  filter_upwards [cond_ennreal (μ := μ) (m := m) E hE, h] with ω h1 h2 h3
  rw [h1, h2 h3]

omit mΩ in
/-- (helper) One more clean test. -/
theorem clean_succ (A : ℕ → Set Ω) (n : ℕ) :
    {ω | ∀ i < n + 1, ω ∉ A i} = (A n)ᶜ ∩ {ω | ∀ i < n, ω ∉ A i} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, Nat.lt_succ_iff_lt_or_eq]
  constructor
  · exact fun h => ⟨h n (Or.inr rfl), fun i hi => h i (Or.inl hi)⟩
  · rintro ⟨h1, h2⟩ i (hi | rfl)
    · exact h2 i hi
    · exact h1

/-- **Tests one by one, all clean: at most.** `A i` is the event that test `i` fails (finds the checks blind), and `F i`
what is known before it. If each of `N` tests, given what is known before it and no failure so far, fails with chance at
least `s`, then all `N` come back clean with chance at most `(1 − s) ^ N`. The tests need not be independent: what an
adversary or the tester does between them may depend on all that `F` holds. -/
theorem clean_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (s : ℝ) (hs1 : s ≤ 1) (N : ℕ)
    (h : ∀ i < N, ∀ᵐ ω ∂μ, (∀ k < i, ω ∉ A k) → s ≤ (μ⟦A i|F i⟧) ω) :
    μ {ω | ∀ i < N, ω ∉ A i} ≤ ENNReal.ofReal ((1 - s) ^ N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [clean_succ, pow_succ, mul_comm, ENNReal.ofReal_mul (by linarith)]
    refine (inter_le_of_bound (F.le n) _ _ (F.le _ _ (hA n)).compl (BlindRace.running_known F A hA n) (1 - s) ?_).trans
      (mul_le_mul_right (ih fun i hi => h i (by omega)) _)
    filter_upwards [h n (by omega), BlindRace.cond_compl (μ := μ) (F.le n) (A n) (F.le _ _ (hA n))] with ω h1 h2 h3
    have := h1 h3
    linarith

/-- **Tests one by one, all clean: exactly.** If each of `N` tests, given what is known before it and no failure so far,
fails with chance exactly `s`, all `N` come back clean with chance exactly `(1 − s) ^ N`. -/
theorem clean_eq [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (s : ℝ) (hs1 : s ≤ 1) (N : ℕ)
    (h : ∀ i < N, ∀ᵐ ω ∂μ, (∀ k < i, ω ∉ A k) → (μ⟦A i|F i⟧) ω = s) :
    μ {ω | ∀ i < N, ω ∉ A i} = ENNReal.ofReal ((1 - s) ^ N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [clean_succ, pow_succ, mul_comm ((1 - s) ^ n), ENNReal.ofReal_mul (by linarith), ← ih fun i hi => h i (by omega)]
    refine inter_eq_of_cond (F.le n) _ _ (F.le _ _ (hA n)).compl (BlindRace.running_known F A hA n) (1 - s) ?_
    filter_upwards [h n (by omega), BlindRace.cond_compl (μ := μ) (F.le n) (A n) (F.le _ _ (hA n))] with ω h1 h2 h3
    have := h1 h3
    linarith

/-- (helper) `(1 − s) ^ N ≤ α` exactly when `s` is at least `1 − α ^ (1 / N)`. -/
theorem clean_pow_le_iff (α s : ℝ) (hα : 0 < α) (hs1 : s ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    (1 - s) ^ N ≤ α ↔ 1 - α ^ (1 / (N : ℝ)) ≤ s := by
  have h1 : (α ^ (1 / (N : ℝ))) ^ N = α := by rw [one_div]; exact Real.rpow_inv_natCast_pow hα.le (by omega)
  have h2 : 0 ≤ α ^ (1 / (N : ℝ)) := Real.rpow_nonneg hα.le _
  constructor
  · intro h
    rw [← h1] at h
    have := (pow_le_pow_iff_left₀ (by linarith) h2 (by omega)).1 h
    linarith
  · intro h
    rw [← h1]
    exact pow_le_pow_left₀ (by linarith) (by linarith) N

/-- **The bound read from a clean record covers.** Let each of `N ≥ 1` tests taken one by one, given what is known
before it and no failure so far, fail with chance at least `s`. A rule that reads the one-sided bound `1 − α ^ (1 / N)`
from a clean record, and claims nothing from any other, is right about `s` with chance at least `1 − α`. -/
theorem clean_bound_covers [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (s : ℝ) (hs1 : s ≤ 1) (N : ℕ) (hN : 1 ≤ N) (α : ℝ) (hα : 0 < α)
    (h : ∀ i < N, ∀ᵐ ω ∂μ, (∀ k < i, ω ∉ A k) → s ≤ (μ⟦A i|F i⟧) ω) :
    ENNReal.ofReal (1 - α) ≤ μ {ω | (∀ i < N, ω ∉ A i) → s ≤ 1 - α ^ (1 / (N : ℝ))} := by
  by_cases hb : s ≤ 1 - α ^ (1 / (N : ℝ))
  · simp only [hb, implies_true, Set.ofPred_true, measure_univ]
    exact ENNReal.ofReal_le_one.2 (by linarith)
  · have hset : {ω | (∀ i < N, ω ∉ A i) → s ≤ 1 - α ^ (1 / (N : ℝ))} = {ω | ∀ i < N, ω ∉ A i}ᶜ := by
      ext ω; simp only [hb, Set.mem_ofPred_eq, Set.mem_compl_iff, imp_false]
    have hm : MeasurableSet {ω | ∀ i < N, ω ∉ A i} := F.le _ _ (BlindRace.running_known F A hA N)
    rw [hset, prob_compl_eq_one_sub hm, ENNReal.ofReal_sub _ hα.le, ENNReal.ofReal_one]
    refine tsub_le_tsub_left ((clean_le F A hA s hs1 N h).trans (ENNReal.ofReal_le_ofReal ?_)) _
    exact (clean_pow_le_iff α s hα hs1 N hN).2 (le_of_not_ge hb)

/-- (definition) Tests that fail independently, each with chance `s`: the outcomes are coins, `true` for a failure. -/
noncomputable def coins (s : unitInterval) : Measure (ℕ → Bool) := Measure.infinitePi fun _ => BlindRace.coin s

instance coins_prob (s : unitInterval) : IsProbabilityMeasure (coins s) := by
  unfold coins; infer_instance

/-- (helper) A test's result is known before the next. -/
theorem coins_known (i : ℕ) : MeasurableSet[BlindRace.past Bool (i + 1)] {ω : ℕ → Bool | ω i = true} := by
  exact BlindRace.past_known {true} (measurableSet_singleton _) i

/-- (helper) The premise of `clean_eq` can be met at every `s`: given all earlier results, each test fails with chance
exactly `s`. -/
theorem coins_exact (s : unitInterval) (i : ℕ) :
    (coins s)⟦{ω | ω i = true}|BlindRace.past Bool i⟧ =ᵐ[coins s] fun _ => (s : ℝ) := by
  have h := BlindRace.cond_past (BlindRace.coin s) {true} (measurableSet_singleton _) i
  rw [measureReal_def, BlindRace.coin_true, ENNReal.toReal_ofReal s.2.1] at h
  exact h

/-- (helper) The chance that `N` such tests all come back clean. -/
theorem coins_clean (s : unitInterval) (N : ℕ) :
    coins s {ω | ∀ i < N, ω i = false} = ENNReal.ofReal ((1 - s) ^ N) := by
  have h := clean_eq (μ := coins s) (BlindRace.past Bool) (fun i => {ω | ω i = true}) coins_known s s.2.2 N
    fun i _ => (coins_exact s i).mono fun ω h _ => h
  simpa using h

/-- **No smaller deterministic endpoint covers.** For every `b` below `1 − α ^ (1 / N)` there is a chance `s > b` such
that `N` tests, each failing with chance exactly `s` given all before it, all come back clean with chance above `α`: a
rule that reads `b` from a clean record is then wrong about `s` with chance above `α`. -/
theorem no_smaller_endpoint (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (N : ℕ) (hN : 1 ≤ N) (b : ℝ)
    (hb : b < 1 - α ^ (1 / (N : ℝ))) :
    ∃ s : unitInterval, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ b < s ∧
      ENNReal.ofReal α < coins s {ω | ∀ i < N, ω i = false} := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : 0 < 1 - α ^ (1 / (N : ℝ)) := by
    have := Real.rpow_lt_one hα.le hα1 (one_div_pos.2 hN0)
    linarith
  have h1 : 0 < α ^ (1 / (N : ℝ)) := Real.rpow_pos_of_pos hα _
  obtain ⟨s, hs, hs'⟩ := exists_between (max_lt hb h0)
  have hs0 : 0 < s := (le_max_right _ _).trans_lt hs
  have hs1 : s < 1 := by linarith
  refine ⟨⟨s, hs0.le, hs1.le⟩, hs0, hs1, (le_max_left _ _).trans_lt hs, ?_⟩
  rw [coins_clean, ENNReal.ofReal_lt_ofReal_iff (pow_pos (by simpa using hs1) N)]
  by_contra h2
  have h3 := (clean_pow_le_iff α s hα hs1.le N hN).1 (not_lt.1 h2)
  linarith

/-- **Every rule with this confidence reads at least `1 − α ^ (1 / N)` from a clean record.** Let `U` give a bound for
every record of `N` tests (`true` for a failure). If, whatever the chance `s` in `(0, 1)` with which each test fails,
`U` lies below `s` with chance at most `α`, its value on the clean record is at least `1 − α ^ (1 / N)`. -/
theorem clean_rule_ge (α : ℝ) (hα : 0 < α) (hα1 : α < 1) (N : ℕ) (hN : 1 ≤ N) (U : (Fin N → Bool) → ℝ)
    (h : ∀ s : unitInterval, 0 < (s : ℝ) → (s : ℝ) < 1 → coins s {ω | U (fun i => ω i) < s} ≤ ENNReal.ofReal α) :
    1 - α ^ (1 / (N : ℝ)) ≤ U fun _ => false := by
  by_contra hb
  obtain ⟨s, hs0, hs1, hs, h1⟩ := no_smaller_endpoint α hα hα1 N hN _ (not_le.1 hb)
  refine absurd (h1.trans_le (measure_mono fun ω hω => ?_)) (not_lt.2 (h s hs0 hs1))
  have h2 : (fun i : Fin N => ω i) = fun _ => false := funext fun i => hω i i.2
  simpa only [Set.mem_ofPred_eq, h2] using hs

end Veil.LedgerSpace
