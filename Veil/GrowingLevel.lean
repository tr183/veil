/-
veil: release 56, a level that can grow by itself (Proposition 11.25) and a ledger of expected numbers
(Proposition 11.15(d)). PROOFS, 23 December 2026.
The statements are those of statements/GrowingLevel_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Recovering

/-!
# Veil.GrowingLevel: a level of harm that can grow by itself

Copies that copy, an outbreak, and a run on a bank add to themselves. The level after a round is `f t ω` of the level
before it. The maps `f t` are random, independent over the rounds, of one law, nondecreasing, and continuous from the
left; a map holds the round's recovery, its growth, and the constant work, with nothing refused. Levels are nonnegative
numbers (`ℝ≥0`) in parts (a) and (b), and real numbers in part (c).

1. `block_lemma`, the lemma that Section 11 uses for every certainty: events decided within blocks, whose chances given
   the past before the block have an infinite sum, occur infinitely often almost surely; `no_block_chance_le`, the
   chance that none of them occurs in `n` blocks.
2. Part (a): `never_exceeds`. Part (b): `certain_to_exceed`, by `ladder` (finitely many steps of positive chance lead
   past the threshold; it is here that continuity from the left is used). `crossing_keeps_a_chance`: the same from a
   level `b` instead of from an empty one, with one chance and no certainty; `growth_crosses` and
   `multiplied_level_crosses`: with growth possible at every level above zero, constant work of any size crosses.
   `shrinking_case` and `weakening_case`: the criterion for Propositions 11.21 and 11.20; `worked_doubling`.
3. Part (c): `crossing_chance_le`, for levels that depend on each other in any way; `charge_by_the_unit`, the case
   `κ = 1`.
4. Proposition 11.15(d): `expected_ledger` and, for all time, `expected_ledger_all_time`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.GrowingLevel

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. The block lemma -/

/-- **The block lemma (Section 11).** `F i` is the past before block `i`, and the event `A i` is decided within block
`i`. If, given every past before the block, `A i` has chance at least `c i ≥ 0`, and the `c i` have an infinite sum,
then almost surely infinitely many of the events occur. It is the second Borel–Cantelli lemma given the past. -/
theorem block_lemma [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (c : ℕ → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc : ¬ Summable c)
    (h : ∀ i, ∀ᵐ ω ∂μ, c i ≤ (μ⟦A i|F i⟧) ω) : ∀ᵐ ω ∂μ, ∃ᶠ i in atTop, ω ∈ A i := by
  let s : ℕ → Set Ω := fun n => match n with | 0 => ∅ | n + 1 => A n
  have hs : ∀ n, MeasurableSet[F n] (s n) := by
    rintro (_ | n)
    · exact @MeasurableSet.empty _ (F 0)
    · exact hA n
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg hc0).1 hc
  filter_upwards [ae_mem_limsup_atTop_iff μ hs, ae_all_iff.2 h] with ω h1 h2
  have h3 : ω ∈ limsup s atTop := h1.2 (tendsto_atTop_mono (fun n => sum_le_sum fun k _ => h2 k) hdiv)
  rw [mem_limsup_iff_frequently_mem] at h3
  rw [frequently_atTop] at h3 ⊢
  intro n
  obtain ⟨m, hm, h4⟩ := h3 (n + 1)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact ⟨k, by omega, h4⟩

/-- **How soon (Section 11, with the block lemma).** The chance that none of the events occurs in the `n` blocks from
block `j` on is at most the product of the `1 − c i`, and so at most the exponential of minus their sum. -/
theorem no_block_chance_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (A : ℕ → Set Ω)
    (hA : ∀ i, MeasurableSet[F (i + 1)] (A i)) (c : ℕ → ℝ) (h : ∀ i, ∀ᵐ ω ∂μ, c i ≤ (μ⟦A i|F i⟧) ω) (j n : ℕ) :
    μ.real (⋂ i ∈ range n, (A (j + i))ᶜ) ≤ ∏ i ∈ range n, (1 - c (j + i)) ∧
      ∏ i ∈ range n, (1 - c (j + i)) ≤ Real.exp (-∑ i ∈ range n, c (j + i)) := by
  have hAm : ∀ i, MeasurableSet (A i) := fun i => F.le _ _ (hA i)
  have hc1 : ∀ i, 0 ≤ 1 - c i := fun i => by
    have h1 : μ⟦A i|F i⟧ ≤ᵐ[μ] fun _ => (1 : ℝ) := by
      have h2 : μ⟦A i|F i⟧ ≤ᵐ[μ] μ[fun _ => (1 : ℝ)|F i] :=
        condExp_mono ((integrable_const (1 : ℝ)).indicator (hAm i)) (integrable_const _)
          (Eventually.of_forall fun ω => Set.indicator_le_self' (fun _ _ => zero_le_one) ω)
      rwa [condExp_const (F.le i)] at h2
    obtain ⟨ω, h2, h3⟩ := (h1.and (h i)).exists
    exact sub_nonneg.2 (h3.trans h2)
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      set S := ⋂ i ∈ range n, (A (j + i))ᶜ with hS
      have hSm : MeasurableSet[F (j + n)] S := by
        refine MeasurableSet.biInter (Set.to_countable _) fun i hi => ?_
        exact (F.mono (show j + i + 1 ≤ j + n by have := mem_range.1 hi; omega) _ (hA (j + i))).compl
      have h1 : ⋂ i ∈ range (n + 1), (A (j + i))ᶜ = S ∩ (A (j + n))ᶜ := by
        rw [hS, range_add_one, set_biInter_insert, Set.inter_comm]
      have h2 : c (j + n) * μ.real S ≤ μ.real (S ∩ A (j + n)) := by
        have h3 : ∫ ω in S, (μ⟦A (j + n)|F (j + n)⟧) ω ∂μ = μ.real (S ∩ A (j + n)) := by
          rw [setIntegral_condExp (F.le _) ((integrable_const (1 : ℝ)).indicator (hAm _)) hSm,
            setIntegral_indicator (hAm _)]
          simp
        have h4 : ∫ _ in S, c (j + n) ∂μ = c (j + n) * μ.real S := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [← h3, ← h4]
        exact setIntegral_mono_ae (integrable_const _).integrableOn integrable_condExp.integrableOn (h (j + n))
      have h5 : μ.real (S ∩ A (j + n)) + μ.real (S \ A (j + n)) = μ.real S :=
        measureReal_inter_add_sdiff (s := S) (hAm _)
      rw [h1, ← Set.sdiff_eq, prod_range_succ]
      calc μ.real (S \ A (j + n)) ≤ μ.real S * (1 - c (j + n)) := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (hc1 _)
  · rw [← sum_neg_distrib, Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => hc1 _) fun i _ => by linarith [Real.add_one_le_exp (-c (j + i))]

/-! ### 2. Never, or certainly (parts (a) and (b)) -/

/-- (definition) The level after `t` rounds: from `X₀`, each round's map in turn. -/
def level (f : ℕ → Ω → ℝ≥0 → ℝ≥0) (X₀ : Ω → ℝ≥0) : ℕ → Ω → ℝ≥0
  | 0, ω => X₀ ω
  | t + 1, ω => f t ω (level f X₀ t ω)

/-- **Never (Proposition 11.25(a)).** If the start is at most `y` and `f y ≤ y` almost surely, then almost surely the
level never exceeds `y`. The rounds may depend on each other: only the common law and the order of each map are used.
-/
theorem never_exceeds (f : ℕ → Ω → ℝ≥0 → ℝ≥0) (X₀ : Ω → ℝ≥0) (hmono : ∀ t ω, Monotone (f t ω))
    (hlaw : ∀ t, IdentDistrib (f t) (f 0) μ μ) (y : ℝ≥0) (hX₀ : ∀ ω, X₀ ω ≤ y) (hy : ∀ᵐ ω ∂μ, f 0 ω y ≤ y) :
    ∀ᵐ ω ∂μ, ∀ t, level f X₀ t ω ≤ y := by
  have h1 : ∀ t, ∀ᵐ ω ∂μ, f t ω y ≤ y := fun t =>
    (hlaw t).symm.ae_mem_snd (t := {g : ℝ≥0 → ℝ≥0 | g y ≤ y})
      (measurableSet_le (measurable_pi_apply y) measurable_const) hy
  filter_upwards [ae_all_iff.2 h1] with ω h2 t
  induction t with
  | zero => exact hX₀ ω
  | succ t ih => exact (hmono t ω ih).trans (h2 t)

omit mΩ in
/-- (helper) If in `N` rounds in a row the maps take each `a i` above `a (i + 1)`, a level that starts at or above `a
0` stands at or above `a i` after `i` of them. -/
theorem run_climbs (f : ℕ → Ω → ℝ≥0 → ℝ≥0) (X₀ : Ω → ℝ≥0) (hmono : ∀ t ω, Monotone (f t ω)) (a : ℕ → ℝ≥0) (N s : ℕ)
    (ω : Ω) (hs : a 0 ≤ level f X₀ s ω) (h : ∀ i < N, a (i + 1) < f (s + i) ω (a i)) :
    ∀ i ≤ N, a i ≤ level f X₀ (s + i) ω := by
  intro i
  induction i with
  | zero => intro _; exact hs
  | succ i ih =>
    intro hi
    exact (h i (by omega)).le.trans (hmono _ ω (ih (by omega)))

/-- (helper) From `b`, if no level in `[b, x]` is kept almost surely, finitely many steps of positive chance lead past
`x`. The supremum of the levels so reached cannot lie at or below `x`: from it some step of positive chance goes
strictly higher, and continuity from the left gives that step to a level just below it. -/
theorem ladder (f₀ : Ω → ℝ≥0 → ℝ≥0) (hcont : ∀ ω y, ContinuousWithinAt (f₀ ω) (Set.Iic y) y) (b x : ℝ≥0)
    (hno : ∀ y, b ≤ y → y ≤ x → ¬ ∀ᵐ ω ∂μ, f₀ ω y ≤ y) :
    ∃ (N : ℕ) (a : ℕ → ℝ≥0), a 0 = b ∧ x < a N ∧ ∀ i < N, μ {ω | a (i + 1) < f₀ ω (a i)} ≠ 0 := by
  -- the levels that finitely many steps of positive chance reach
  set R : Set ℝ≥0 := {y | ∃ (N : ℕ) (a : ℕ → ℝ≥0), a 0 = b ∧ a N = y ∧ ∀ i < N, μ {ω | a (i + 1) < f₀ ω (a i)} ≠ 0}
    with hR
  have hstep : ∀ y ∈ R, ∀ z, μ {ω | z < f₀ ω y} ≠ 0 → z ∈ R := by
    rintro y ⟨N, a, h0, hN, h⟩ z hz
    refine ⟨N + 1, fun i => if i ≤ N then a i else z, by simp [h0], by simp, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | rfl
    · simp only [ite_eq_left (show i ≤ N by omega), ite_eq_left (show i + 1 ≤ N by omega)]; exact h i h1
    · simp only [le_refl, ite_true, ite_eq_right (show ¬ i + 1 ≤ i by omega), hN]; exact hz
  by_contra hcon
  have hle : ∀ y ∈ R, y ≤ x := by
    rintro y ⟨N, a, h0, hN, h⟩
    by_contra hy
    exact hcon ⟨N, a, h0, by rw [hN]; exact not_le.1 hy, h⟩
  have hbR : b ∈ R := ⟨0, fun _ => b, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have hbdd : BddAbove R := ⟨x, hle⟩
  set s := sSup R with hs
  have hbs : b ≤ s := le_csSup hbdd hbR
  have hsx : s ≤ x := csSup_le ⟨b, hbR⟩ hle
  obtain ⟨u, -, hu1, hu2⟩ := exists_seq_tendsto_sSup ⟨b, hbR⟩ hbdd
  -- from the supremum a step of positive chance goes strictly higher
  have h1 : ∃ n : ℕ, μ {ω | s + 1 / (n + 1) < f₀ ω s} ≠ 0 := by
    by_contra h2
    push Not at h2
    refine hno s hbs hsx ?_
    filter_upwards [ae_all_iff.2 fun n : ℕ => (measure_eq_zero_iff_ae_notMem.1 (h2 n))] with ω h3
    by_contra h4
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (tsub_pos_of_lt (not_le.1 h4))
    exact h3 n (by
      have := add_lt_add_left hn s
      simpa [add_tsub_cancel_of_le (not_le.1 h4).le, add_comm] using this)
  obtain ⟨n, hn⟩ := h1
  set c : ℝ≥0 := s + 1 / (n + 1) with hc
  have hsc : s < c := lt_add_of_pos_right s (by positivity)
  -- by continuity from the left the same step can be taken from a level just below
  have h2 : ∃ k, μ {ω | c < f₀ ω (u k)} ≠ 0 := by
    by_contra h3
    push Not at h3
    refine hn (measure_mono_null (t := ⋃ k, {ω | c < f₀ ω (u k)}) (fun ω hω => ?_) (measure_iUnion_null h3))
    have h4 : Tendsto (fun k => f₀ ω (u k)) atTop (𝓝 (f₀ ω s)) :=
      (hcont ω s).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu1, Eventually.of_forall fun k => le_csSup hbdd (hu2 k)⟩)
    obtain ⟨k, hk⟩ := (h4.eventually (lt_mem_nhds (show c < f₀ ω s from hω))).exists
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  obtain ⟨k, hk⟩ := h2
  exact absurd (le_csSup hbdd (hstep _ (hu2 k) c hk)) (not_le.2 hsc)

/-- **Certainly (Proposition 11.25(b)).** The maps are independent, of one law, nondecreasing, and continuous from the
left. If no `y ≤ x` has `f y ≤ y` almost surely, then from every start, a random one included, the level almost surely
exceeds `x` in infinitely many rounds. -/
theorem certain_to_exceed (f : ℕ → Ω → ℝ≥0 → ℝ≥0) (X₀ : Ω → ℝ≥0) (hm : ∀ t, Measurable (f t))
    (hind : iIndepFun f μ) (hlaw : ∀ t, IdentDistrib (f t) (f 0) μ μ) (hmono : ∀ t ω, Monotone (f t ω))
    (hcont : ∀ t ω y, ContinuousWithinAt (f t ω) (Set.Iic y) y) (x : ℝ≥0)
    (hno : ∀ y ≤ x, ¬ ∀ᵐ ω ∂μ, f 0 ω y ≤ y) : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < level f X₀ t ω := by
  obtain ⟨N, a, ha0, haN, ha⟩ := ladder (μ := μ) (f 0) (hcont 0) 0 x fun y _ hy => hno y hy
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by rw [h, ha0] at haN; exact absurd haN (not_lt.2 (zero_le))
  have hset : ∀ i, MeasurableSet {g : ℝ≥0 → ℝ≥0 | a (i + 1) < g (a i)} := fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply _)
  have hq : ∀ t i, μ {ω | a (i + 1) < f t ω (a i)} = μ {ω | a (i + 1) < f 0 ω (a i)} := fun t i =>
    (hlaw t).measure_mem_eq (hset i)
  obtain ⟨i₀, hi₀, hmin⟩ := (range N).exists_min_image (fun i => μ {ω | a (i + 1) < f 0 ω (a i)})
    ⟨0, mem_range.2 hN⟩
  let E : ℕ → Set Ω := fun t => f t ⁻¹' {g | a (t % N + 1) < g (a (t % N))}
  have hE : ∀ t, MeasurableSet (E t) := fun t => hm t (hset _)
  have hEind : iIndepSet E μ := (iIndepSet_iff_meas_biInter hE).2 fun S =>
    hind.measure_inter_preimage_eq_mul S fun i _ => hset _
  have h1 := Recovering.run_io E hE hEind N (μ {ω | a (i₀ + 1) < f 0 ω (a i₀)}) (ha i₀ (mem_range.1 hi₀)) fun t => by
    have h2 := hmin (t % N) (mem_range.2 (Nat.mod_lt t hN))
    rwa [← hq t (t % N)] at h2
  filter_upwards [h1] with ω h2
  rw [frequently_atTop] at h2 ⊢
  intro n
  obtain ⟨j, hj, h3⟩ := h2 n
  refine ⟨j * N + N, (hj.trans (Nat.le_mul_of_pos_right j hN)).trans (Nat.le_add_right _ _), ?_⟩
  refine haN.trans_le (run_climbs f X₀ hmono a N (j * N) ω (by rw [ha0]; exact zero_le) (fun i hi => ?_) N le_rfl)
  have h4 := h3 i hi
  have h5 : (j * N + i) % N = i := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  simp only [E, h5] at h4
  exact h4

/-- **A crossing keeps a chance (after Proposition 11.25).** From a level of at least `b`, if no `y` in `[b, x]` has `f
y ≤ y` almost surely, the level exceeds `x` at some time with positive chance. With maps that hold no work this is a
gate that refuses everything once something is out. -/
theorem crossing_keeps_a_chance (f : ℕ → Ω → ℝ≥0 → ℝ≥0) (X₀ : Ω → ℝ≥0)
    (hind : iIndepFun f μ) (hlaw : ∀ t, IdentDistrib (f t) (f 0) μ μ) (hmono : ∀ t ω, Monotone (f t ω))
    (hcont : ∀ t ω y, ContinuousWithinAt (f t ω) (Set.Iic y) y) (b x : ℝ≥0) (hX₀ : ∀ ω, b ≤ X₀ ω)
    (hgrow : ∀ y, b ≤ y → y ≤ x → ¬ ∀ᵐ ω ∂μ, f 0 ω y ≤ y) : 0 < μ {ω | ∃ t, x < level f X₀ t ω} := by
  obtain ⟨N, a, ha0, haN, ha⟩ := ladder (μ := μ) (f 0) (hcont 0) b x hgrow
  have hset : ∀ i, MeasurableSet {g : ℝ≥0 → ℝ≥0 | a (i + 1) < g (a i)} := fun i =>
    measurableSet_lt measurable_const (measurable_pi_apply _)
  have h1 := hind.measure_inter_preimage_eq_mul (range N) (sets := fun i => {g | a (i + 1) < g (a i)}) fun i _ => hset i
  refine lt_of_lt_of_le (b := μ (⋂ i ∈ range N, f i ⁻¹' {g | a (i + 1) < g (a i)})) ?_ (measure_mono fun ω hω => ?_)
  · rw [h1, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i hi
    rw [(hlaw i).measure_mem_eq (hset i)]
    exact ha i (mem_range.1 hi)
  · simp only [Set.mem_iInter, mem_range] at hω
    refine ⟨0 + N, haN.trans_le (run_climbs f X₀ hmono a N 0 ω (by rw [ha0]; exact hX₀ ω) (fun i hi => ?_) N le_rfl)⟩
    rw [zero_add]
    exact hω i hi

/-- **Growth at every level (after Proposition 11.25).** `g t` is what a round leaves of a level when no work is
admitted, and growth is possible at every level above zero: no `y` in `(0, x]` has `g y ≤ y` almost surely. Then
constant work that adds any `b > 0` a round takes the level above `x` in infinitely many rounds, almost surely. -/
theorem growth_crosses (g : ℕ → Ω → ℝ≥0 → ℝ≥0) (X₀ : Ω → ℝ≥0) (hm : ∀ t, Measurable (g t)) (hind : iIndepFun g μ)
    (hlaw : ∀ t, IdentDistrib (g t) (g 0) μ μ) (hmono : ∀ t ω, Monotone (g t ω))
    (hcont : ∀ t ω y, ContinuousWithinAt (g t ω) (Set.Iic y) y) (b x : ℝ≥0) (hb : 0 < b)
    (hgrow : ∀ y, 0 < y → y ≤ x → ¬ ∀ᵐ ω ∂μ, g 0 ω y ≤ y) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < level (fun t ω y => g t ω y + b) X₀ t ω := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hadd : Measurable fun h : ℝ≥0 → ℝ≥0 => fun y => h y + b :=
    Measurable.of_eval fun y => (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ≥0) y).add_const b
  refine certain_to_exceed (fun t ω y => g t ω y + b) X₀ (fun t => hadd.comp (hm t))
    (hind.comp (fun _ h y => h y + b) fun _ => hadd) (fun t => (hlaw t).comp hadd)
    (fun t ω y z hyz => add_le_add (hmono t ω hyz) le_rfl) (fun t ω y => (hcont t ω y).add continuousWithinAt_const) x
    fun y hy h1 => ?_
  rcases eq_or_ne y 0 with rfl | h0
  · obtain ⟨ω, hω⟩ := h1.exists
    exact absurd (le_trans le_add_self hω) (not_le.2 hb)
  · exact hgrow y (pos_iff_ne_zero.2 h0) hy (h1.mono fun ω hω => le_trans le_self_add hω)

/-- **A level that is multiplied (after Proposition 11.25).** Each round multiplies the level by `M t` and adds `b >
0`. If `M t` exceeds one with positive chance, the level almost surely exceeds every `x` in infinitely many rounds,
however small `M t` is on average. -/
theorem multiplied_level_crosses (M : ℕ → Ω → ℝ≥0) (X₀ : Ω → ℝ≥0) (hm : ∀ t, Measurable (M t)) (hind : iIndepFun M μ)
    (hlaw : ∀ t, IdentDistrib (M t) (M 0) μ μ) (hgrow : ¬ ∀ᵐ ω ∂μ, M 0 ω ≤ 1) (b x : ℝ≥0) (hb : 0 < b) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < level (fun t ω y => M t ω * y + b) X₀ t ω := by
  have hmul : Measurable fun (c : ℝ≥0) (y : ℝ≥0) => c * y := Measurable.of_eval fun y => measurable_id.mul_const y
  refine growth_crosses (fun t ω y => M t ω * y) X₀ (fun t => hmul.comp (hm t))
    (hind.comp (fun _ c y => c * y) fun _ => hmul) (fun t => (hlaw t).comp hmul)
    (fun t ω y z hyz => mul_le_mul_right hyz _)
    (fun t ω y => (continuous_const.mul continuous_id).continuousWithinAt) b x hb fun y hy _ h1 => ?_
  refine hgrow (h1.mono fun ω hω => ?_)
  by_contra h2
  exact absurd hω (not_le.2 (lt_mul_of_one_lt_left hy (not_le.1 h2)))

/-- **Proposition 11.21 is a case.** For the maps `y ↦ (1 − ϱ) y + A`, with `A` the round's random addition (`ν e`
there), some level in `[0, x]` is kept almost surely exactly when `A ≤ ϱ x` almost surely. -/
theorem shrinking_case (ϱ x : ℝ) (hϱ0 : 0 ≤ ϱ) (hx : 0 ≤ x) (A : Ω → ℝ) :
    (∃ y ∈ Set.Icc 0 x, ∀ᵐ ω ∂μ, (1 - ϱ) * y + A ω ≤ y) ↔ ∀ᵐ ω ∂μ, A ω ≤ ϱ * x := by
  constructor
  · rintro ⟨y, hy, h⟩
    filter_upwards [h] with ω h1
    nlinarith [mul_le_mul_of_nonneg_left hy.2 hϱ0]
  · intro h
    refine ⟨x, ⟨hx, le_rfl⟩, ?_⟩
    filter_upwards [h] with ω h1
    linarith

/-- **Proposition 11.20 is a case.** For the map `y ↦ y − r y + c`, some level in `[0, x]` is kept exactly when
recovery at some level there is at least the constant work `c`. -/
theorem weakening_case (r : ℝ → ℝ) (c x : ℝ) :
    (∃ y ∈ Set.Icc 0 x, y - r y + c ≤ y) ↔ ∃ y ∈ Set.Icc 0 x, c ≤ r y := by
  exact exists_congr fun y => and_congr_right fun _ => by constructor <;> intro h <;> linarith

/-- **The figures after Proposition 11.25.** A level that halves in nine rounds of ten and doubles in the tenth shrinks
by 35 percent a round on average. With `1/1000` of the threshold added a round, ten doublings in a row carry it from
empty past the threshold, and nine do not. -/
theorem worked_doubling : (9 / 10 : ℝ) * (1 / 2) + 1 / 10 * 2 = 1 - 35 / 100 ∧
    (fun y : ℝ => 2 * y + 1 / 1000)^[10] 0 = 1023 / 1000 ∧ (1 : ℝ) < 1023 / 1000 ∧
      (fun y : ℝ => 2 * y + 1 / 1000)^[9] 0 < 1 := by
  norm_num [Function.iterate_succ, Function.comp]

/-! ### 3. The chance of a crossing (part (c)) -/

/-- (helper) A bounded factor that the past fixes passes through the conditional expectation, under the integral. -/
theorem integral_mul_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (Z f : Ω → ℝ) (hZ : StronglyMeasurable[m] Z) (C : ℝ) (hC : ∀ ω, |Z ω| ≤ C) (hf : Integrable f μ) :
    ∫ ω, Z ω * f ω ∂μ = ∫ ω, Z ω * (μ[f|m]) ω ∂μ := by
  have h1 := condExp_stronglyMeasurable_mul_of_bound hm hZ hf C (Eventually.of_forall hC)
  calc ∫ ω, Z ω * f ω ∂μ = ∫ ω, (μ[Z * f|m]) ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, Z ω * (μ[f|m]) ω ∂μ := integral_congr_ae h1

/-- (helper) One round of part (c): a factor with conditional mean at most one does not raise the mean of what the past
fixes, and an addition with conditional mean at most `β` adds at most `β`. -/
theorem one_round {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (Z I M B : Ω → ℝ) (hZ : StronglyMeasurable[m] Z) (hI : StronglyMeasurable[m] I) (C : ℝ) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZC : ∀ ω, |Z ω| ≤ C) (hI0 : ∀ ω, 0 ≤ I ω) (hI1 : ∀ ω, |I ω| ≤ 1) (hMi : Integrable M μ) (hBi : Integrable B μ)
    (hM : ∀ᵐ ω ∂μ, (μ[M|m]) ω ≤ 1) (β : ℝ) (hβ : 0 ≤ β) (hB : ∀ᵐ ω ∂μ, (μ[B|m]) ω ≤ β) :
    Integrable (fun ω => Z ω * M ω + I ω * B ω) μ ∧ ∫ ω, (Z ω * M ω + I ω * B ω) ∂μ ≤ ∫ ω, Z ω ∂μ + β := by
  have hZi : Integrable Z μ := Integrable.of_bound (hZ.mono hm).aestronglyMeasurable C (Eventually.of_forall hZC)
  have h1 : Integrable (fun ω => Z ω * M ω) μ :=
    hMi.bdd_mul (hZ.mono hm).aestronglyMeasurable (Eventually.of_forall hZC)
  have h2 : Integrable (fun ω => I ω * B ω) μ :=
    hBi.bdd_mul (hI.mono hm).aestronglyMeasurable (Eventually.of_forall hI1)
  refine ⟨h1.add h2, ?_⟩
  have h3 : ∫ ω, Z ω * M ω ∂μ = ∫ ω, Z ω * (μ[M|m]) ω ∂μ := integral_mul_condExp hm Z M hZ C hZC hMi
  have h4 : ∫ ω, I ω * B ω ∂μ = ∫ ω, I ω * (μ[B|m]) ω ∂μ := integral_mul_condExp hm I B hI 1 hI1 hBi
  rw [integral_add h1 h2, h3, h4]
  refine add_le_add ?_ ?_
  · refine integral_mono_ae (Integrable.bdd_mul (c := C) (integrable_condExp (m := m) (f := M))
      (hZ.mono hm).aestronglyMeasurable (Eventually.of_forall hZC)) hZi ?_
    filter_upwards [hM] with ω h3
    exact mul_le_of_le_one_right (hZ0 ω) h3
  · calc _ ≤ ∫ _, β ∂μ := by
          refine integral_mono_ae (Integrable.bdd_mul (c := 1) (integrable_condExp (m := m) (f := B))
            (hI.mono hm).aestronglyMeasurable (Eventually.of_forall hI1)) (integrable_const _) ?_
          filter_upwards [hB] with ω h3
          exact (mul_le_mul_of_nonneg_left h3 (hI0 ω)).trans
            (mul_le_of_le_one_left hβ ((le_abs_self _).trans (hI1 ω)))
      _ = β := by simp

/-- **The chance of a crossing (Proposition 11.25(c)).** The level `X` is known at each round's opening, and `X (t + 1)
≤ M t X t + B t`. The rounds may depend on each other in any way. If for some `κ` in `(0, 1]` the conditional mean of
`M t ^ κ` is at most one and that of `B t ^ κ` at most `β t`, with a finite sum of the `β t` (without one the bound
says nothing), the chance that the level ever reaches `x` is at most `(x₀ ^ κ + Σ β t) / x ^ κ`. -/
theorem crossing_chance_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ)
    (hX : ∀ t, Measurable[F t] (X t)) (hX0 : ∀ t ω, 0 ≤ X t ω) (hM0 : ∀ t ω, 0 ≤ M t ω) (hB0 : ∀ t ω, 0 ≤ B t ω)
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω) (κ : ℝ) (hκ : κ ∈ Set.Ioc (0 : ℝ) 1)
    (hMi : ∀ t, Integrable (fun ω => M t ω ^ κ) μ) (hBi : ∀ t, Integrable (fun ω => B t ω ^ κ) μ)
    (hM : ∀ t, ∀ᵐ ω ∂μ, (μ[fun ω => M t ω ^ κ|F t]) ω ≤ 1) (β : ℕ → ℝ)
    (hB : ∀ t, ∀ᵐ ω ∂μ, (μ[fun ω => B t ω ^ κ|F t]) ω ≤ β t) (hβ : Summable β) (x₀ x : ℝ) (hx₀ : ∀ ω, X 0 ω = x₀)
    (hx : 0 < x) : μ {ω | ∃ t, x ≤ X t ω} ≤ ENNReal.ofReal ((x₀ ^ κ + ∑' t, β t) / x ^ κ) := by
  have hxκ : 0 < x ^ κ := Real.rpow_pos_of_pos hx κ
  -- the paths that have not crossed by round `t`
  set T : ℕ → Set Ω := fun t => {ω | ∀ s ≤ t, X s ω < x} with hT
  have hTm : ∀ t, MeasurableSet[F t] (T t) := fun t => by
    have h1 : T t = ⋂ s ∈ {s | s ≤ t}, {ω | X s ω < x} := by ext ω; simp [hT]
    rw [h1]
    exact MeasurableSet.biInter (Set.to_countable _) fun s hs =>
      measurableSet_lt ((hX s).mono (F.mono hs) le_rfl) measurable_const
  have hTm' : ∀ t, MeasurableSet (T t) := fun t => F.le t _ (hTm t)
  have hXm : ∀ t, Measurable (X t) := fun t => (hX t).mono (F.le t) le_rfl
  have hβ0 : ∀ t, 0 ≤ β t := fun t => by
    have h1 : ∀ᵐ ω ∂μ, 0 ≤ (μ[fun ω => B t ω ^ κ|F t]) ω :=
      condExp_nonneg (Eventually.of_forall fun ω => Real.rpow_nonneg (hB0 t ω) κ)
    obtain ⟨ω, h2, h3⟩ := (h1.and (hB t)).exists
    exact h2.trans h3
  -- the level's power on those paths
  set Z : ℕ → Ω → ℝ := fun t => (T t).indicator fun ω => X t ω ^ κ with hZ
  have hZm : ∀ t, StronglyMeasurable[F t] (Z t) := fun t =>
    (((hX t).pow_const κ).indicator (hTm t)).stronglyMeasurable
  have hZ0 : ∀ t ω, 0 ≤ Z t ω := fun t ω => Set.indicator_nonneg (fun ω _ => Real.rpow_nonneg (hX0 t ω) κ) ω
  have hZb : ∀ t ω, |Z t ω| ≤ x ^ κ := fun t ω => by
    rw [abs_of_nonneg (hZ0 t ω)]
    by_cases h : ω ∈ T t
    · simp only [hZ, Set.indicator_of_mem h]
      exact Real.rpow_le_rpow (hX0 t ω) (h t le_rfl).le hκ.1.le
    · simp only [hZ, Set.indicator_of_notMem h]; exact hxκ.le
  have hZi : ∀ t, Integrable (Z t) μ := fun t =>
    Integrable.of_bound ((hZm t).mono (F.le t)).aestronglyMeasurable (x ^ κ) (Eventually.of_forall (hZb t))
  have hci : ∀ t, Integrable ((T t)ᶜ.indicator fun _ => x ^ κ) μ := fun t =>
    (integrable_const _).indicator (hTm' t).compl
  have key : ∀ t, ∫ ω, ((T t)ᶜ.indicator (fun _ => x ^ κ) ω + Z t ω) ∂μ ≤ x₀ ^ κ + ∑ s ∈ range t, β s := by
    intro t
    induction t with
    | zero =>
      rw [sum_range_zero, add_zero]
      calc ∫ ω, ((T 0)ᶜ.indicator (fun _ => x ^ κ) ω + Z 0 ω) ∂μ ≤ ∫ _, x₀ ^ κ ∂μ := by
            refine integral_mono ((hci 0).add (hZi 0)) (integrable_const _) fun ω => ?_
            by_cases h : ω ∈ T 0
            · simp [hZ, h, hx₀]
            · have h1 : x ≤ x₀ := by
                by_contra h2
                exact h fun s hs => by rw [Nat.le_zero.1 hs, hx₀]; exact not_le.1 h2
              simp only [hZ, Set.indicator_of_mem (Set.mem_compl h), Set.indicator_of_notMem h, add_zero]
              exact Real.rpow_le_rpow hx.le h1 hκ.1.le
        _ = x₀ ^ κ := by simp
    | succ t ih =>
      obtain ⟨hint, hle⟩ := one_round (F.le t) (Z t) ((T t).indicator fun _ => (1 : ℝ)) (fun ω => M t ω ^ κ)
        (fun ω => B t ω ^ κ) (hZm t) (stronglyMeasurable_const.indicator (hTm t)) (x ^ κ) (hZ0 t) (hZb t)
        (fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
        (fun ω => by by_cases h : ω ∈ T t <;> simp [h]) (hMi t) (hBi t) (hM t) (β t) (hβ0 t) (hB t)
      have h1 : ∀ᵐ ω ∂μ, (T (t + 1))ᶜ.indicator (fun _ => x ^ κ) ω + Z (t + 1) ω ≤
          (T t)ᶜ.indicator (fun _ => x ^ κ) ω + (Z t ω * M t ω ^ κ +
            (T t).indicator (fun _ => (1 : ℝ)) ω * B t ω ^ κ) := by
        filter_upwards [hstep t] with ω h2
        have h3 : X (t + 1) ω ^ κ ≤ X t ω ^ κ * M t ω ^ κ + B t ω ^ κ := by
          calc X (t + 1) ω ^ κ ≤ (M t ω * X t ω + B t ω) ^ κ := Real.rpow_le_rpow (hX0 _ ω) h2 hκ.1.le
            _ ≤ (M t ω * X t ω) ^ κ + B t ω ^ κ :=
                Real.rpow_add_le_add_rpow (mul_nonneg (hM0 t ω) (hX0 t ω)) (hB0 t ω) hκ.1.le hκ.2
            _ = X t ω ^ κ * M t ω ^ κ + B t ω ^ κ := by rw [Real.mul_rpow (hM0 t ω) (hX0 t ω), mul_comm]
        by_cases h4 : ω ∈ T t
        · have h5 : ω ∉ (T t)ᶜ := Set.notMem_compl_iff.2 h4
          rw [Set.indicator_of_notMem h5, zero_add, Set.indicator_of_mem h4, one_mul]
          simp only [hZ, Set.indicator_of_mem h4]
          by_cases h6 : ω ∈ T (t + 1)
          · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 h6), zero_add, Set.indicator_of_mem h6]; exact h3
          · rw [Set.indicator_of_mem (Set.mem_compl h6), Set.indicator_of_notMem h6, add_zero]
            refine le_trans (Real.rpow_le_rpow hx.le ?_ hκ.1.le) h3
            by_contra h7
            exact h6 fun s hs => (Nat.le_succ_iff.1 hs).elim (h4 s) fun h8 => by rw [h8]; exact not_le.1 h7
        · have h6 : ω ∉ T (t + 1) := fun h => h4 fun s hs => h s (hs.trans (Nat.le_succ t))
          simp [hZ, h4, h6]
      calc ∫ ω, ((T (t + 1))ᶜ.indicator (fun _ => x ^ κ) ω + Z (t + 1) ω) ∂μ
          ≤ ∫ ω, ((T t)ᶜ.indicator (fun _ => x ^ κ) ω + (Z t ω * M t ω ^ κ +
              (T t).indicator (fun _ => (1 : ℝ)) ω * B t ω ^ κ)) ∂μ :=
            integral_mono_ae ((hci _).add (hZi _)) ((hci t).add hint) h1
        _ = ∫ ω, (T t)ᶜ.indicator (fun _ => x ^ κ) ω ∂μ + ∫ ω, (Z t ω * M t ω ^ κ +
              (T t).indicator (fun _ => (1 : ℝ)) ω * B t ω ^ κ) ∂μ := integral_add (hci t) hint
        _ ≤ ∫ ω, (T t)ᶜ.indicator (fun _ => x ^ κ) ω ∂μ + (∫ ω, Z t ω ∂μ + β t) := add_le_add le_rfl hle
        _ = ∫ ω, ((T t)ᶜ.indicator (fun _ => x ^ κ) ω + Z t ω) ∂μ + β t := by
            rw [integral_add (hci t) (hZi t)]; ring
        _ ≤ x₀ ^ κ + ∑ s ∈ range (t + 1), β s := by rw [sum_range_succ]; linarith
  have h2 : ∀ t, μ (T t)ᶜ ≤ ENNReal.ofReal ((x₀ ^ κ + ∑' t, β t) / x ^ κ) := by
    intro t
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hxκ).2 ?_)
    have h3 : ∫ ω, (T t)ᶜ.indicator (fun _ => x ^ κ) ω ∂μ = μ.real (T t)ᶜ * x ^ κ := by
      rw [integral_indicator (hTm' t).compl, setIntegral_const, smul_eq_mul]
    have h4 := key t
    rw [integral_add (hci t) (hZi t), h3] at h4
    have h5 : 0 ≤ ∫ ω, Z t ω ∂μ := integral_nonneg (hZ0 t)
    have h6 := hβ.sum_le_tsum (range t) fun s _ => hβ0 s
    linarith
  have h3 : {ω | ∃ t, x ≤ X t ω} = ⋃ t, (T t)ᶜ := by
    ext ω
    simp only [hT, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_compl_iff, not_forall, not_lt]
    exact ⟨fun ⟨t, h4⟩ => ⟨t, t, le_rfl, h4⟩, fun ⟨_, s, _, h4⟩ => ⟨s, h4⟩⟩
  have h4 : Monotone fun t => (T t)ᶜ := fun s t hst => Set.compl_subset_compl.2 fun ω h u hu => h u (hu.trans hst)
  rw [h3, h4.measure_iUnion]
  exact iSup_le h2

/-- **A charge by the unit (after Proposition 11.25, `κ = 1`).** Where the level does not grow on average and a unit of
work adds at most `ν` on average, the work `e t` costs `ν / x` a unit: the chance that the level ever reaches `x` is at
most `x₀ / x + (ν / x) Σ e t`. -/
theorem charge_by_the_unit [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ)
    (hX : ∀ t, Measurable[F t] (X t)) (hX0 : ∀ t ω, 0 ≤ X t ω) (hM0 : ∀ t ω, 0 ≤ M t ω) (hB0 : ∀ t ω, 0 ≤ B t ω)
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω) (hMi : ∀ t, Integrable (M t) μ)
    (hBi : ∀ t, Integrable (B t) μ) (hM : ∀ t, ∀ᵐ ω ∂μ, (μ[M t|F t]) ω ≤ 1) (ν : ℝ) (e : ℕ → ℝ) (he : Summable e)
    (hB : ∀ t, ∀ᵐ ω ∂μ, (μ[B t|F t]) ω ≤ ν * e t) (x₀ x : ℝ) (hx₀ : ∀ ω, X 0 ω = x₀) (hx : 0 < x) :
    μ {ω | ∃ t, x ≤ X t ω} ≤ ENNReal.ofReal (x₀ / x + ν / x * ∑' t, e t) := by
  have h1 := crossing_chance_le (μ := μ) F X M B hX hX0 hM0 hB0 hstep 1 ⟨one_pos, le_rfl⟩
    (by simpa using hMi) (by simpa using hBi) (by simpa using hM) (fun t => ν * e t) (by simpa using hB)
    (he.mul_left ν) x₀ x hx₀ hx
  rw [Real.rpow_one, Real.rpow_one, tsum_mul_left] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1; ring

/-! ### 4. A ledger of expected numbers (Proposition 11.15(d)) -/

/-- **Frequent injuries (Proposition 11.15(d)).** `N t` is the number of serious injuries of round `t`, `G t` that the
certificates hold at its opening, and `a t` its allotment, which may depend on the history. If at each history at which
the certificates hold the allotment bounds the expected number in that round, and the allotments through `T` sum to at
most `ε₂` on every path, the expected number by `T`, counted in the rounds that open with the certificates holding, is
at most `ε₂`. `ε₂` may exceed one. -/
theorem expected_ledger [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F t] (G t)) (N : ℕ → Ω → ℝ) (hN : ∀ t, Integrable (N t) μ) (a : ℕ → Ω → ℝ)
    (ha : ∀ t, Integrable (a t) μ) (ha0 : ∀ t ω, 0 ≤ a t ω) (T : ℕ)
    (hround : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → (μ[N t|F t]) ω ≤ a t ω) (ε₂ : ℝ)
    (hsum : ∀ᵐ ω ∂μ, ∑ t ∈ range T, a t ω ≤ ε₂) :
    ∫ ω, ∑ t ∈ range T, (G t).indicator (N t) ω ∂μ ≤ ε₂ := by
  calc ∫ ω, ∑ t ∈ range T, (G t).indicator (N t) ω ∂μ = ∑ t ∈ range T, ∫ ω, (G t).indicator (N t) ω ∂μ :=
        integral_finsetSum _ fun t _ => (hN t).indicator (F.le t _ (hG t))
    _ ≤ ∑ t ∈ range T, ∫ ω, a t ω ∂μ := by
        refine sum_le_sum fun t ht => ?_
        rw [integral_indicator (F.le t _ (hG t)), ← setIntegral_condExp (F.le t) (hN t) (hG t),
          ← integral_indicator (F.le t _ (hG t))]
        refine integral_mono_ae (integrable_condExp.indicator (F.le t _ (hG t))) (ha t) ?_
        filter_upwards [hround t (mem_range.1 ht)] with ω h1
        by_cases h2 : ω ∈ G t
        · rw [Set.indicator_of_mem h2]; exact h1 h2
        · rw [Set.indicator_of_notMem h2]; exact ha0 t ω
    _ = ∫ ω, ∑ t ∈ range T, a t ω ∂μ := (integral_finsetSum _ fun t _ => ha t).symm
    _ ≤ ∫ _, ε₂ ∂μ := integral_mono_ae (integrable_finsetSum _ fun t _ => ha t) (integrable_const _) hsum
    _ = ε₂ := by simp

/-- **Frequent injuries, for all time (Proposition 11.15(d)).** If the allotments through every `T` sum to at most
`ε₂`, the expected number over all rounds that open with the certificates holding is at most `ε₂`. -/
theorem expected_ledger_all_time [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (G : ℕ → Set Ω)
    (hG : ∀ t, MeasurableSet[F t] (G t)) (N : ℕ → Ω → ℝ) (hN : ∀ t, Integrable (N t) μ) (hN0 : ∀ t ω, 0 ≤ N t ω)
    (a : ℕ → Ω → ℝ) (ha : ∀ t, Integrable (a t) μ) (ha0 : ∀ t ω, 0 ≤ a t ω)
    (hround : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → (μ[N t|F t]) ω ≤ a t ω) (ε₂ : ℝ)
    (hsum : ∀ T, ∀ᵐ ω ∂μ, ∑ t ∈ range T, a t ω ≤ ε₂) :
    ∫⁻ ω, ∑' t, ENNReal.ofReal ((G t).indicator (N t) ω) ∂μ ≤ ENNReal.ofReal ε₂ := by
  have hi : ∀ t, Integrable ((G t).indicator (N t)) μ := fun t => (hN t).indicator (F.le t _ (hG t))
  have h0 : ∀ t ω, 0 ≤ (G t).indicator (N t) ω := fun t ω => Set.indicator_nonneg (fun ω _ => hN0 t ω) ω
  rw [lintegral_tsum fun t => (hi t).aemeasurable.ennreal_ofReal, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun T => ?_
  rw [← lintegral_finsetSum' _ fun t _ => (hi t).aemeasurable.ennreal_ofReal]
  have h1 : ∀ ω, ∑ t ∈ range T, ENNReal.ofReal ((G t).indicator (N t) ω) =
      ENNReal.ofReal (∑ t ∈ range T, (G t).indicator (N t) ω) := fun ω =>
    (ENNReal.ofReal_sum_of_nonneg fun t _ => h0 t ω).symm
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun t _ => hi t)
    (Eventually.of_forall fun ω => sum_nonneg fun t _ => h0 t ω)]
  exact ENNReal.ofReal_le_ofReal (expected_ledger F G hG N hN a ha ha0 T (fun t _ => hround t) ε₂ (hsum T))

end Veil.GrowingLevel
