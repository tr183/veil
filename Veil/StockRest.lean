/-
veil: release 57, what Section 11 leaves to paper about stocks of harm (Propositions 11.4(d), 11.20, 11.22, 11.23, and
11.25(c), and the text after Propositions 11.16 and 11.24). PROOFS, 23 December 2026.
The statements are those of statements/StockRest_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.GrowingLevel
import Veil.JoinedLaw
import Veil.Recovering
import Veil.RecoveringII
import Veil.RecoveringIII
import Veil.Stock2

/-!
# Veil.StockRest: levels of harm that recover, the steps that were left to paper

A level `X t` of harm (`X t` is the level after `t` rounds) loses a part of itself in every round and takes in what
the round's work adds. The severe harm comes when it passes the threshold `x` (the paper's `x*`). `F t` is what is
known before round `t`, and rounds count from `0`, so round `t` leads from `X t` to `X (t + 1)`.

1. Proposition 11.25(c), from the text's premises alone: `crossing_chance`, and `crossing_given_start` for a random
   start known at the outset, given that start. The conditional means are Mathlib's for functions with values in
   `[0, ∞]` (`μ⁻[f|F t]`), so nothing is asked about integrability, and the sum of the `β t` may be infinite, when the
   bound says nothing. `unit_charge`: the case `κ = 1`.
2. Proposition 11.20 for every path that recovers at least `r(y)`: `level_to_hold_every_path`, `most_every_path`.
3. Proposition 11.22 with one law for every exposure, and chance exactly `α`: `one_law_every_exposure`.
4. The last sentence of Proposition 11.23, on what other sources hold: `other_sources_gate`, `other_sources_admits`,
   `other_sources_no_more`.
5. Proposition 11.4(d) with latest rounds that may be "never" (`⊤`): `register_gate_keeps_below`,
   `register_never_rises`, `never_is_a_cap` (such work has a lifetime cap), `after_stop` (what is in motion when
   exposure stops), and `register_agrees` (with finite latest rounds it is the register of `Veil.Stock2`).
6. After Proposition 11.16, doses with an exponential tail given every past, without independence:
   `tail_given_every_past`, `finitely_often_given_every_past`.
7. After Proposition 11.16, a bound on a moment of order `a > 1`: `moment_round`, `moment_ever`, `moment_schedule`
   (work `c / (t + n)` will do), and the converse `moment_sum_needed`.
8. After Proposition 11.24, rounds at their worst that keep coming: `worst_rounds_cross`.
9. After Proposition 11.24, recovery that weakens as the level rises, with a lower line `x'`: `weakening_never`,
   `weakening_bound`, `weakening_kinds`, and the figures `worked_weakening`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.StockRest

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. The chance of a crossing from the text's premises alone (Proposition 11.25(c)) -/

/-- (helper) If the mean of `U` given `m` is at most `C`, then `E[G U] ≤ C E[G]` for every nonnegative `G` that `m`
decides. -/
theorem lintegral_mul_le_of_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (G U : Ω → ℝ≥0∞) (hG : Measurable[m] G) (hU : Measurable U) (C : ℝ≥0∞)
    (h : μ⁻[U|m] ≤ᵐ[μ] fun _ => C) : ∫⁻ ω, G ω * U ω ∂μ ≤ C * ∫⁻ ω, G ω ∂μ := by
  refine RecoveringIII.lintegral_mul_le_of_past hm U hU C (fun A hA => ?_) G hG
  rw [← setLIntegral_condLExp hm μ U hA]
  calc ∫⁻ ω in A, (μ⁻[U|m]) ω ∂μ ≤ ∫⁻ _ in A, C ∂μ := lintegral_mono_ae (ae_restrict_of_ae h)
    _ = C * μ A := by rw [setLIntegral_const]

/-- (helper) The count behind Proposition 11.25(c), round by round, on any event `A` known at the outset: `x ^ κ` for
each path that has reached `x` by round `t`, and the power of the level on the others. -/
theorem crossing_by [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ≥0)
    (hX : ∀ t, Measurable[F t] (X t)) (hM : ∀ t, Measurable (M t)) (hB : ∀ t, Measurable (B t))
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hMc : ∀ t, μ⁻[fun ω => (M t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => 1) (β : ℕ → ℝ≥0∞)
    (hBc : ∀ t, μ⁻[fun ω => (B t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => β t) (x : ℝ≥0)
    (A : Set Ω) (hA : MeasurableSet[F 0] A) (t : ℕ) :
    (x : ℝ≥0∞) ^ κ * μ (A ∩ {ω | ∃ s ≤ t, x ≤ X s ω}) +
        ∫⁻ ω in A ∩ {ω | ∀ s ≤ t, X s ω < x}, (X t ω : ℝ≥0∞) ^ κ ∂μ ≤
      ∫⁻ ω in A, (X 0 ω : ℝ≥0∞) ^ κ ∂μ + (∑ s ∈ range t, β s) * μ A := by
  have hTm : ∀ t, MeasurableSet[F t] {ω | ∀ s ≤ t, X s ω < x} := fun t => by
    have h1 : {ω | ∀ s ≤ t, X s ω < x} = ⋂ s ∈ {s | s ≤ t}, {ω | X s ω < x} := by ext ω; simp
    rw [h1]
    exact MeasurableSet.biInter (Set.to_countable _) fun s hs =>
      measurableSet_lt ((hX s).mono (F.mono hs) le_rfl) measurable_const
  have hXm : ∀ t, Measurable (X t) := fun t => (hX t).mono (F.le t) le_rfl
  have hXκ : ∀ t, Measurable[F t] fun ω => (X t ω : ℝ≥0∞) ^ κ := fun t => (hX t).coe_nnreal_ennreal.pow_const κ
  have hAm := F.le 0 _ hA
  -- a set on which the level stands at or above `x` counts for `x ^ κ`
  have hmark : ∀ t (S : Set Ω), MeasurableSet S → (∀ ω ∈ S, x ≤ X t ω) →
      (x : ℝ≥0∞) ^ κ * μ S ≤ ∫⁻ ω in S, (X t ω : ℝ≥0∞) ^ κ ∂μ := by
    intro t S hS h
    rw [← setLIntegral_const]
    exact setLIntegral_mono ((hXκ t).mono (F.le t) le_rfl) fun ω hω =>
      ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 (h ω hω)) hκ0.le
  induction t with
  | zero =>
    rw [sum_range_zero, zero_mul, add_zero]
    have hS : MeasurableSet (A ∩ {ω | ∃ s ≤ 0, x ≤ X s ω}) := by
      have h1 : {ω | ∃ s ≤ 0, x ≤ X s ω} = {ω | x ≤ X 0 ω} := by ext ω; simp
      rw [h1]; exact hAm.inter (measurableSet_le measurable_const (hXm 0))
    refine (add_le_add_left (hmark 0 _ hS fun ω h => ?_) _).trans ?_
    · obtain ⟨-, s, hs, h1⟩ := h; rwa [Nat.le_zero.1 hs] at h1
    · rw [← lintegral_union (hAm.inter (F.le 0 _ (hTm 0)))]
      · exact lintegral_mono_set (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      · refine Set.disjoint_left.2 fun ω h1 h2 => ?_
        obtain ⟨-, s, hs, h3⟩ := h1
        exact absurd h3 (not_le.2 (h2.2 s hs))
  | succ t ih =>
    set S := A ∩ {ω | ∀ s ≤ t, X s ω < x} with hS
    have hSm : MeasurableSet[F t] S := (F.mono (Nat.zero_le t) _ hA).inter (hTm t)
    have hSm' : MeasurableSet S := F.le t _ hSm
    have hT' : MeasurableSet {ω | ∀ s ≤ t + 1, X s ω < x} := F.le _ _ (hTm (t + 1))
    -- one round, on the paths that have not crossed
    have h1 : ∫⁻ ω in S, (X (t + 1) ω : ℝ≥0∞) ^ κ ∂μ ≤ ∫⁻ ω in S, (X t ω : ℝ≥0∞) ^ κ ∂μ + β t * μ A := by
      have hMm : Measurable fun ω => (M t ω : ℝ≥0∞) ^ κ := (hM t).coe_nnreal_ennreal.pow_const κ
      have hBm : Measurable fun ω => (B t ω : ℝ≥0∞) ^ κ := (hB t).coe_nnreal_ennreal.pow_const κ
      calc ∫⁻ ω in S, (X (t + 1) ω : ℝ≥0∞) ^ κ ∂μ
          ≤ ∫⁻ ω in S, ((X t ω : ℝ≥0∞) ^ κ * (M t ω : ℝ≥0∞) ^ κ + (B t ω : ℝ≥0∞) ^ κ) ∂μ := by
            refine lintegral_mono_ae (ae_restrict_of_ae ?_)
            filter_upwards [hstep t] with ω h2
            calc (X (t + 1) ω : ℝ≥0∞) ^ κ ≤ ((M t ω : ℝ≥0∞) * X t ω + B t ω) ^ κ :=
                  ENNReal.rpow_le_rpow (by exact_mod_cast h2) hκ0.le
              _ ≤ ((M t ω : ℝ≥0∞) * X t ω) ^ κ + (B t ω : ℝ≥0∞) ^ κ := ENNReal.rpow_add_le_add_rpow _ _ hκ0.le hκ1
              _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hκ0.le, mul_comm]
        _ = ∫⁻ ω, S.indicator (fun ω => (X t ω : ℝ≥0∞) ^ κ) ω * (M t ω : ℝ≥0∞) ^ κ ∂μ +
              ∫⁻ ω, S.indicator (fun _ => 1) ω * (B t ω : ℝ≥0∞) ^ κ ∂μ := by
            rw [← lintegral_indicator hSm', ← lintegral_add_right]
            · refine lintegral_congr fun ω => ?_
              by_cases h2 : ω ∈ S <;> simp [h2]
            · exact (measurable_const.indicator hSm').mul hBm
        _ ≤ 1 * ∫⁻ ω, S.indicator (fun ω => (X t ω : ℝ≥0∞) ^ κ) ω ∂μ + β t * ∫⁻ ω, S.indicator (fun _ => 1) ω ∂μ :=
            add_le_add (lintegral_mul_le_of_cond (F.le t) _ _ ((hXκ t).indicator hSm) hMm 1 (hMc t))
              (lintegral_mul_le_of_cond (F.le t) _ _ (measurable_const.indicator hSm) hBm (β t) (hBc t))
        _ ≤ _ := by
            rw [one_mul, lintegral_indicator hSm', lintegral_indicator hSm', setLIntegral_const, one_mul]
            gcongr
            exact Set.inter_subset_left
    -- the paths that cross in this round
    set N := S ∩ {ω | x ≤ X (t + 1) ω} with hN
    have hNm : MeasurableSet N := hSm'.inter (measurableSet_le measurable_const (hXm (t + 1)))
    have h2 : A ∩ {ω | ∃ s ≤ t + 1, x ≤ X s ω} ⊆ A ∩ {ω | ∃ s ≤ t, x ≤ X s ω} ∪ N := by
      rintro ω ⟨h3, s, hs, h4⟩
      by_cases h5 : ∃ s ≤ t, x ≤ X s ω
      · exact Or.inl ⟨h3, h5⟩
      · push Not at h5
        refine Or.inr ⟨⟨h3, h5⟩, ?_⟩
        rcases Nat.le_succ_iff.1 hs with h6 | h6
        · exact absurd h4 (not_le.2 (h5 s h6))
        · rwa [h6] at h4
    have h3 : ∫⁻ ω in N, (X (t + 1) ω : ℝ≥0∞) ^ κ ∂μ +
        ∫⁻ ω in A ∩ {ω | ∀ s ≤ t + 1, X s ω < x}, (X (t + 1) ω : ℝ≥0∞) ^ κ ∂μ ≤
          ∫⁻ ω in S, (X (t + 1) ω : ℝ≥0∞) ^ κ ∂μ := by
      rw [← lintegral_union (hAm.inter hT')]
      · refine lintegral_mono_set (Set.union_subset Set.inter_subset_left fun ω h => ⟨h.1, fun s hs => ?_⟩)
        exact h.2 s (hs.trans (Nat.le_succ t))
      · exact Set.disjoint_left.2 fun ω h4 h5 => absurd h4.2 (not_le.2 (h5.2 _ le_rfl))
    calc _ ≤ ((x : ℝ≥0∞) ^ κ * μ (A ∩ {ω | ∃ s ≤ t, x ≤ X s ω}) + (x : ℝ≥0∞) ^ κ * μ N) +
          ∫⁻ ω in A ∩ {ω | ∀ s ≤ t + 1, X s ω < x}, (X (t + 1) ω : ℝ≥0∞) ^ κ ∂μ := by
            gcongr
            rw [← mul_add]
            gcongr
            exact (measure_mono h2).trans (measure_union_le _ _)
      _ ≤ (x : ℝ≥0∞) ^ κ * μ (A ∩ {ω | ∃ s ≤ t, x ≤ X s ω}) + ∫⁻ ω in S, (X (t + 1) ω : ℝ≥0∞) ^ κ ∂μ := by
            rw [add_assoc]
            gcongr
            refine le_trans ?_ h3
            gcongr
            exact hmark (t + 1) N hNm fun ω h => h.2
      _ ≤ (x : ℝ≥0∞) ^ κ * μ (A ∩ {ω | ∃ s ≤ t, x ≤ X s ω}) +
            (∫⁻ ω in S, (X t ω : ℝ≥0∞) ^ κ ∂μ + β t * μ A) := by gcongr
      _ ≤ (∫⁻ ω in A, (X 0 ω : ℝ≥0∞) ^ κ ∂μ + (∑ s ∈ range t, β s) * μ A) + β t * μ A := by
            rw [← add_assoc]; gcongr
      _ = _ := by rw [sum_range_succ, add_mul, add_assoc]

/-- (helper) Proposition 11.25(c) on any event `A` known at the outset, for all time. -/
theorem crossing_on [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ≥0)
    (hX : ∀ t, Measurable[F t] (X t)) (hM : ∀ t, Measurable (M t)) (hB : ∀ t, Measurable (B t))
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hMc : ∀ t, μ⁻[fun ω => (M t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => 1) (β : ℕ → ℝ≥0∞)
    (hBc : ∀ t, μ⁻[fun ω => (B t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => β t) (x : ℝ≥0) (hx : 0 < x)
    (A : Set Ω) (hA : MeasurableSet[F 0] A) :
    μ (A ∩ {ω | ∃ t, x ≤ X t ω}) ≤ ∫⁻ ω in A, ((X 0 ω : ℝ≥0∞) ^ κ + ∑' t, β t) / (x : ℝ≥0∞) ^ κ ∂μ := by
  have hxκ0 : (x : ℝ≥0∞) ^ κ ≠ 0 := by simp [hx.ne', hκ0]
  have hxκt : (x : ℝ≥0∞) ^ κ ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hκ0.le ENNReal.coe_ne_top
  have h1 : A ∩ {ω | ∃ t, x ≤ X t ω} = ⋃ t, A ∩ {ω | ∃ s ≤ t, x ≤ X s ω} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨h, t, h2⟩ => ⟨t, h, t, le_rfl, h2⟩, fun ⟨t, h, s, _, h2⟩ => ⟨h, s, h2⟩⟩
  have hmono : Monotone fun t => A ∩ {ω | ∃ s ≤ t, x ≤ X s ω} := fun t t' h ω ⟨h2, s, hs, h3⟩ =>
    ⟨h2, s, hs.trans h, h3⟩
  rw [h1, hmono.measure_iUnion]
  refine iSup_le fun t => ?_
  have h2 : (x : ℝ≥0∞) ^ κ * μ (A ∩ {ω | ∃ s ≤ t, x ≤ X s ω}) ≤
      ∫⁻ ω in A, ((X 0 ω : ℝ≥0∞) ^ κ + ∑' t, β t) ∂μ := by
    rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    refine (le_self_add.trans (crossing_by F X M B hX hM hB hstep κ hκ0 hκ1 hMc β hBc x A hA t)).trans ?_
    gcongr
    exact sum_le_tsum _
  simp only [ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hxκ0), ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl hxκ0) (Or.inl hxκt), mul_comm]
  exact h2

/-- **The chance of a crossing, given the start (Proposition 11.25(c)).** The levels `X t` are at least `0` and known
at each round's opening, with a random start `X 0` known at the outset, and `X (t + 1) ≤ M t X t + B t`. The rounds
may depend on each other in any way. If for some `κ` in `(0, 1]` the mean of `M t ^ κ` given the past is at most one,
and that of `B t ^ κ` at most `β t`, then the chance, given what is known at the outset, that the level ever reaches
`x` is at most `(X 0 ^ κ + Σ β t) / x ^ κ`. -/
theorem crossing_given_start [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ≥0)
    (hX : ∀ t, Measurable[F t] (X t)) (hM : ∀ t, Measurable (M t)) (hB : ∀ t, Measurable (B t))
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hMc : ∀ t, μ⁻[fun ω => (M t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => 1) (β : ℕ → ℝ≥0∞)
    (hBc : ∀ t, μ⁻[fun ω => (B t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => β t) (x : ℝ≥0) (hx : 0 < x) :
    μ⁻[{ω | ∃ t, x ≤ X t ω}.indicator 1|F 0] ≤ᵐ[μ] fun ω => ((X 0 ω : ℝ≥0∞) ^ κ + ∑' t, β t) / (x : ℝ≥0∞) ^ κ := by
  have hEm : MeasurableSet {ω | ∃ t, x ≤ X t ω} := by
    have h1 : {ω | ∃ t, x ≤ X t ω} = ⋃ t, {ω | x ≤ X t ω} := by ext ω; simp
    rw [h1]
    exact MeasurableSet.iUnion fun t => measurableSet_le measurable_const ((hX t).mono (F.le t) le_rfl)
  have hR : Measurable[F 0] fun ω => ((X 0 ω : ℝ≥0∞) ^ κ + ∑' t, β t) / (x : ℝ≥0∞) ^ κ :=
    (((hX 0).coe_nnreal_ennreal.pow_const κ).add_const _).div_const _
  refine ae_le_of_ae_le_trim (hm := F.le 0) (ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (measurable_condLExp _ _ _) fun A hA _ => ?_)
  rw [setLIntegral_trim (F.le 0) (measurable_condLExp _ _ _) hA, setLIntegral_trim (F.le 0) hR hA,
    setLIntegral_condLExp (F.le 0) μ _ hA]
  have h2 : ∫⁻ ω in A, {ω | ∃ t, x ≤ X t ω}.indicator 1 ω ∂μ = μ (A ∩ {ω | ∃ t, x ≤ X t ω}) := by
    rw [lintegral_indicator_one hEm, Measure.restrict_apply hEm, Set.inter_comm]
  rw [h2]
  exact crossing_on F X M B hX hM hB hstep κ hκ0 hκ1 hMc β hBc x hx A hA

/-- **The chance of a crossing (Proposition 11.25(c)).** The premises are the text's and no more.
`X (t + 1) ≤ M t X t + B t`, with nonnegative factors and additions that may depend on the past in any way; for some
`κ` in `(0, 1]` the mean of `M t ^ κ` given the past is at most one, and that of `B t ^ κ` at most `β t`; the start is
at most `x₀`. Then the chance that the level ever reaches `x` is at most `(x₀ ^ κ + Σ β t) / x ^ κ`. Proved and not
assumed: that the means are finite. The sum may be infinite. -/
theorem crossing_chance [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ≥0)
    (hX : ∀ t, Measurable[F t] (X t)) (hM : ∀ t, Measurable (M t)) (hB : ∀ t, Measurable (B t))
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω) (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hMc : ∀ t, μ⁻[fun ω => (M t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => 1) (β : ℕ → ℝ≥0∞)
    (hBc : ∀ t, μ⁻[fun ω => (B t ω : ℝ≥0∞) ^ κ|F t] ≤ᵐ[μ] fun _ => β t) (x₀ x : ℝ≥0) (hx₀ : ∀ᵐ ω ∂μ, X 0 ω ≤ x₀)
    (hx : 0 < x) : μ {ω | ∃ t, x ≤ X t ω} ≤ ((x₀ : ℝ≥0∞) ^ κ + ∑' t, β t) / (x : ℝ≥0∞) ^ κ := by
  have h1 := crossing_on F X M B hX hM hB hstep κ hκ0 hκ1 hMc β hBc x hx Set.univ MeasurableSet.univ
  rw [Set.univ_inter, Measure.restrict_univ] at h1
  refine h1.trans ((lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const, measure_univ, mul_one]))
  filter_upwards [hx₀] with ω h2
  gcongr

/-- **A charge by the unit (after Proposition 11.25, `κ = 1`).** Where the level does not grow on average and a unit
of work adds at most `ν` on average, the chance that the level ever reaches `x` is at most `x₀ / x + (ν / x) Σ e t`.
The total work may be infinite, and then nothing is claimed. -/
theorem unit_charge [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (X M B : ℕ → Ω → ℝ≥0)
    (hX : ∀ t, Measurable[F t] (X t)) (hM : ∀ t, Measurable (M t)) (hB : ∀ t, Measurable (B t))
    (hstep : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ M t ω * X t ω + B t ω)
    (hMc : ∀ t, μ⁻[fun ω => (M t ω : ℝ≥0∞)|F t] ≤ᵐ[μ] fun _ => 1) (ν : ℝ≥0) (e : ℕ → ℝ≥0)
    (hBc : ∀ t, μ⁻[fun ω => (B t ω : ℝ≥0∞)|F t] ≤ᵐ[μ] fun _ => ν * e t) (x₀ x : ℝ≥0) (hx₀ : ∀ᵐ ω ∂μ, X 0 ω ≤ x₀)
    (hx : 0 < x) : μ {ω | ∃ t, x ≤ X t ω} ≤ x₀ / x + ν / x * ∑' t, (e t : ℝ≥0∞) := by
  have h1 := crossing_chance F X M B hX hM hB hstep 1 one_pos le_rfl (by simpa using hMc) (fun t => ν * e t)
    (by simpa using hBc) x₀ x hx₀ hx
  rw [ENNReal.rpow_one, ENNReal.rpow_one, ENNReal.tsum_mul_left, ENNReal.add_div] at h1
  refine h1.trans_eq ?_
  rw [ENNReal.mul_div_right_comm]

/-! ### 2. The level to hold, on every path (Proposition 11.20) -/

/-- (definition) A path of Proposition 11.20: from `x₀`, as long as the level is at most `x`, each round recovers at
least `r(y)` at level `y`, and at most the level itself, and adds `c`. -/
structure RecoversAtLeast (r : ℝ → ℝ) (x x₀ c : ℝ) (X : ℕ → ℝ) : Prop where
  start : X 0 = x₀
  step : ∀ t, X t ≤ x → ∃ ϱ, r (X t) ≤ ϱ ∧ ϱ ≤ X t ∧ X (t + 1) = X t - ϱ + c

/-- (definition) The path on which every round recovers exactly `r(y)`, kept where it is once it has passed `x`. -/
noncomputable def exactPath (r : ℝ → ℝ) (x x₀ c : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => if exactPath r x x₀ c t ≤ x then exactPath r x x₀ c t - r (exactPath r x x₀ c t) + c
      else exactPath r x x₀ c t

/-- (helper) It is one of the paths, and it recovers exactly `r(y)` up to `x`. -/
theorem exactPath_recovers (r : ℝ → ℝ) (x x₀ c : ℝ) (hr : ∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y)
    (hx₀ : x₀ ∈ Set.Icc 0 x) (hc : 0 ≤ c) :
    RecoversAtLeast r x x₀ c (exactPath r x x₀ c) ∧
      ∀ t, exactPath r x x₀ c t ≤ x →
        exactPath r x x₀ c (t + 1) = exactPath r x x₀ c t - r (exactPath r x x₀ c t) + c := by
  have h0 : ∀ t, 0 ≤ exactPath r x x₀ c t := by
    intro t
    induction t with
    | zero => exact hx₀.1
    | succ t ih =>
      rw [exactPath]
      split_ifs with h
      · linarith [(hr _ ⟨ih, h⟩).2]
      · exact ih
  have h1 : ∀ t, exactPath r x x₀ c t ≤ x →
      exactPath r x x₀ c (t + 1) = exactPath r x x₀ c t - r (exactPath r x x₀ c t) + c := fun t h => by
    rw [exactPath, ite_eq_left h]
  exact ⟨⟨rfl, fun t h => ⟨_, le_rfl, (hr _ ⟨h0 t, h⟩).2, h1 t h⟩⟩, h1⟩

/-- **The level to hold (Proposition 11.20).** Let `0 ≤ r(y) ≤ y`, `r` be continuous, and `y − r(y)` never fall on
`[0, x]`, and let `c ≥ 0` be added in every round, from `x₀` in `[0, x]`. The level stays at most `x` in every round,
on every path that recovers at least `r(y)` at level `y`, if and only if some level `y` in `[x₀, x]` has `r(y) ≥ c`.
-/
theorem level_to_hold_every_path (r : ℝ → ℝ) (x x₀ c : ℝ) (hcont : ContinuousOn r (Set.Icc 0 x))
    (hr : ∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y) (hmono : MonotoneOn (fun y => y - r y) (Set.Icc 0 x))
    (hx₀ : x₀ ∈ Set.Icc 0 x) (hc : 0 ≤ c) :
    (∀ X, RecoversAtLeast r x x₀ c X → ∀ t, X t ≤ x) ↔ ∃ y ∈ Set.Icc x₀ x, c ≤ r y := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := exactPath_recovers r x x₀ c hr hx₀ hc
    exact (Recovering.level_to_hold r x x₀ c _ hcont hr hmono hx₀ hc rfl h2).1 (h _ h1)
  · rintro ⟨y, hy, hcy⟩ X hX
    have hy0 : y ∈ Set.Icc 0 x := ⟨hx₀.1.trans hy.1, hy.2⟩
    have key : ∀ t, 0 ≤ X t ∧ X t ≤ y := by
      intro t
      induction t with
      | zero => rw [hX.start]; exact ⟨hx₀.1, hy.1⟩
      | succ t ih =>
        have hm : X t ∈ Set.Icc 0 x := ⟨ih.1, ih.2.trans hy.2⟩
        obtain ⟨ϱ, h1, h2, h3⟩ := hX.step t hm.2
        have h4 := hmono hm hy0 ih.2
        simp only at h4
        rw [h3]
        exact ⟨by linarith, by linarith⟩
    exact fun t => (key t).2.trans hy.2

/-- **The most that can be added in every round (Proposition 11.20).** Recovery `r` has a greatest value on `[x₀, x]`,
at some level `y`, and a constant amount `c ≥ 0` keeps every path at most `x` forever exactly when `c ≤ r(y)`. -/
theorem most_every_path (r : ℝ → ℝ) (x x₀ : ℝ) (hcont : ContinuousOn r (Set.Icc 0 x))
    (hr : ∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y) (hmono : MonotoneOn (fun y => y - r y) (Set.Icc 0 x))
    (hx₀ : x₀ ∈ Set.Icc 0 x) :
    ∃ y ∈ Set.Icc x₀ x, (∀ z ∈ Set.Icc x₀ x, r z ≤ r y) ∧
      ∀ c, 0 ≤ c → ((∀ X, RecoversAtLeast r x x₀ c X → ∀ t, X t ≤ x) ↔ c ≤ r y) := by
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hx₀.2)
    (hcont.mono (Set.Icc_subset_Icc_left hx₀.1))
  refine ⟨y, hy, fun z hz => hmax hz, fun c hc => ?_⟩
  rw [level_to_hold_every_path r x x₀ c hcont hr hmono hx₀ hc]
  exact ⟨fun ⟨z, hz, h⟩ => h.trans (hmax hz), fun h => ⟨y, hy, h⟩⟩

/-! ### 3. No sample shows a sure bound: one law for every exposure (Proposition 11.22) -/

/-- (definition) The law of the proof of Proposition 11.22: a unit adds `0` with chance `a`, and otherwise `νbar` plus
an amount with no bound (`k + 1` with chance `2 ^ (−k−1)`; the paper takes an exponential one). -/
noncomputable def missedDose (a : ℝ) (νbar : ℝ≥0) : Measure ℝ≥0 :=
  ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal (1 - a) • RecoveringII.wideDose.map (νbar + ·)

/-- (helper) It is a law, it shows at most `νbar` with chance exactly `a`, and it has no sure bound. -/
theorem missedDose_facts (a : ℝ) (h0 : 0 ≤ a) (h1 : a < 1) (νbar : ℝ≥0) :
    IsProbabilityMeasure (missedDose a νbar) ∧ missedDose a νbar (Set.Iic νbar) = ENNReal.ofReal a ∧
      ∀ y, missedDose a νbar (Set.Ioi y) ≠ 0 := by
  have hm : Measurable fun z : ℝ≥0 => νbar + z := measurable_const.add measurable_id
  refine ⟨⟨?_⟩, ?_, fun y => ?_⟩
  · simp only [missedDose, add_apply, smul_apply, smul_eq_mul, Measure.map_apply hm MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  · have h2 : (fun z : ℝ≥0 => νbar + z) ⁻¹' Set.Iic νbar = {0} := by
      ext z; simp
    simp [missedDose, Measure.map_apply hm measurableSet_Iic, h2, RecoveringII.wideDose_zero]
  · have h2 : Set.Ioi y ⊆ (fun z : ℝ≥0 => νbar + z) ⁻¹' Set.Ioi y := fun z hz =>
      lt_of_lt_of_le hz (le_add_self : z ≤ νbar + z)
    have h3 : (RecoveringII.wideDose.map (νbar + ·)) (Set.Ioi y) ≠ 0 := by
      rw [Measure.map_apply hm measurableSet_Ioi]
      exact fun h => RecoveringII.wideDose_high y (measure_mono_null h2 h)
    simp only [missedDose, add_apply, smul_apply, smul_eq_mul, ne_eq, add_eq_zero, mul_eq_zero, not_and, not_or]
    exact fun _ => ⟨by rw [ENNReal.ofReal_eq_zero]; linarith, h3⟩

/-- **No sample shows a sure bound, with one law for every exposure (Proposition 11.22).** For every `n ≥ 1`, every
`α` in `(0, 1)`, and every `νbar ≥ 0` there is one law of doses under which `n` units tested independently all show at
most `νbar` with chance exactly `α`, and under which, almost surely, every constant exposure `e > 0` after the test
takes every level that counts at least the round's own harm above every threshold, in infinitely many rounds. -/
theorem one_law_every_exposure (n : ℕ) (hn : n ≠ 0) (α : ℝ) (h0 : 0 < α) (h1 : α < 1) (νbar : ℝ≥0) :
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧
      Measure.infinitePi (fun _ : ℕ => ρ) {ω | ∀ i < n, ω i ≤ νbar} = ENNReal.ofReal α ∧
      ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ => ρ), ∀ e : ℝ≥0, 0 < e → ∀ (x : ℝ≥0) (X : ℕ → ℝ≥0),
        (∀ t, e * ω (n + t) ≤ X t) → ∃ᶠ t in atTop, x < X t := by
  obtain ⟨h2, h3, h4⟩ := RecoveringII.root_facts n hn α h0 h1
  obtain ⟨hP, h5, h6⟩ := missedDose_facts (α ^ (1 / (n : ℝ))) h2.le h3 νbar
  obtain ⟨hm, hind, hlaw⟩ := RecoveringII.canonical_doses (missedDose (α ^ (1 / (n : ℝ))) νbar)
  refine ⟨_, hP, ?_, ?_⟩
  · have h7 := RecoveringII.chance_all_in _ _ hm hind hlaw (Set.Iic νbar) measurableSet_Iic n
    simp only [Set.mem_Iic] at h7
    rw [h7, h5, ← ENNReal.ofReal_pow h2.le, h4]
  · filter_upwards [RecoveringII.unbounded_crosses_all _ h6 _ hm hind hlaw] with ω h7 e he x X hX
    refine frequently_atTop.2 fun a => ?_
    obtain ⟨t, ht, h8⟩ := frequently_atTop.1 (h7 e he x) (n + a)
    refine ⟨t - n, by omega, h8.trans_le ?_⟩
    have h9 := hX (t - n)
    rwa [Nat.add_sub_cancel' (by omega : n ≤ t)] at h9

/-! ### 4. What other sources hold (Proposition 11.23) -/

/-- **Where other sources hold up to `zbar` (Proposition 11.23, last sentence, with (a)).** The gate of
`Veil.RecoveringII` run with `x − zbar` in place of `x` keeps the total, what it admitted and what the other sources
hold, at most `x` on every path, whatever is requested. -/
theorem other_sources_gate (x zbar : ℝ) (hz : zbar ≤ x) (τ d : ℕ → ℕ) (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (y : ℕ → ℕ → ℝ) (h1 : ∀ j k, y j k ≤ RecoveringII.gated (x - zbar) τ d r j) (h2 : ∀ j k, d j ≤ k → y j k ≤ 0)
    (z : ℕ → ℝ) (h3 : ∀ t, z t ≤ zbar) (i t : ℕ) (ht : ∀ j < i, τ j ≤ t) :
    ∑ j ∈ range i, y j (t - τ j) + z t ≤ x := by
  linarith [RecoveringII.gated_holds (x - zbar) (by linarith) τ d r hr y h1 h2 i t ht, h3 t]

/-- **It admits the constant exposure that fits (Proposition 11.23, last sentence, with (b)).** With terms of at most
`D` rounds, the gate at `x − zbar` admits `e ≤ (x − zbar) / (νbar D)` in every round, forever. -/
theorem other_sources_admits (x zbar νbar e : ℝ) (hν : 0 < νbar) (he : 0 ≤ e) (D : ℕ) (hD : 1 ≤ D)
    (d : ℕ → ℕ) (hd : ∀ j, d j ≤ D) (hx : e ≤ (x - zbar) / (νbar * D)) (i : ℕ) :
    RecoveringII.gated (x - zbar) id d (fun _ => νbar * e) i = νbar * e := by
  exact RecoveringII.gate_admits_constant_work (x - zbar) νbar e hν he D hD d hd hx i

/-- **Which schedules are safe beside other sources (Proposition 11.23, last sentence).** Every path of the admitted
work, with every course `z` of the other sources between `0` and `zbar`, keeps the total at most `x` if and only if
`νbar` times the work of any `D` rounds in a row is at most `x − zbar`. -/
theorem other_sources_safe_iff (D : ℕ) (νbar : ℝ) (hν : 0 ≤ νbar) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s) (x zbar : ℝ)
    (hz : 0 ≤ zbar) :
    (∀ (y : ℕ → ℕ → ℝ) (z : ℕ → ℝ), (∀ s k, 0 ≤ y s k) → (∀ s k, y s k ≤ νbar * w s) →
      (∀ s k, D ≤ k → y s k = 0) → (∀ t, 0 ≤ z t ∧ z t ≤ zbar) → ∀ t, RecoveringII.lvl y t + z t ≤ x) ↔
      ∀ t, νbar * ∑ k ∈ range (min D (t + 1)), w (t - k) ≤ x - zbar := by
  rw [← RecoveringII.term_safe_iff D νbar hν w hw (x - zbar)]
  constructor
  · intro h y h1 h2 h3 t
    linarith [h y (fun _ => zbar) h1 h2 h3 (fun _ => ⟨hz, le_rfl⟩) t]
  · intro h y z h1 h2 h3 h4 t
    linarith [h y h1 h2 h3 t, (h4 t).2]

/-- **No gate sound on every path admits more (Proposition 11.23, last sentence, with (b)).** If a schedule `w` keeps
the total at most `x` on every path, with every course of the other sources up to `zbar`, and holds the exposure `e`
in `D` rounds in a row, then `e ≤ (x − zbar) / (νbar D)`. -/
theorem other_sources_no_more (D : ℕ) (hD : 1 ≤ D) (νbar : ℝ) (hν : 0 < νbar) (w : ℕ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (x zbar e : ℝ) (hz : 0 ≤ zbar) (s : ℕ) (hrow : ∀ k < D, w (s + k) = e)
    (hsafe : ∀ (y : ℕ → ℕ → ℝ) (z : ℕ → ℝ), (∀ s k, 0 ≤ y s k) → (∀ s k, y s k ≤ νbar * w s) →
      (∀ s k, D ≤ k → y s k = 0) → (∀ t, 0 ≤ z t ∧ z t ≤ zbar) → ∀ t, RecoveringII.lvl y t + z t ≤ x) :
    e ≤ (x - zbar) / (νbar * D) := by
  have h1 := (other_sources_safe_iff D νbar hν.le w hw x zbar hz).1 hsafe (s + D - 1)
  have h2 : ∑ k ∈ range (min D (s + D - 1 + 1)), w (s + D - 1 - k) = D * e := by
    rw [min_eq_left (by omega), sum_congr rfl fun k hk => ?_, sum_const, card_range, nsmul_eq_mul]
    have h3 := mem_range.1 hk
    rw [show s + D - 1 - k = s + (D - 1 - k) by omega]
    exact hrow _ (by omega)
  rw [h2] at h1
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ### 5. Effects whose latest round is "never" (Proposition 11.4(d)) -/

/-- (definition) The register's reserve before round `t` (Proposition 11.4(d)): `ν` times the exposure admitted before
round `t` whose latest round, `s + Δ s`, is `t` or later. `Δ s = ⊤` records "never", and such exposure is counted
whole in every later round. -/
noncomputable def reserve (ν : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (t : ℕ) : ℝ :=
  open Classical in ν * ∑ s ∈ range t, if (t : ℕ∞) ≤ s + Δ s then e s else 0

/-- (definition) The register's other part: from `U₀`, it fades by the share `r` a round and takes in `ν` times an
exposure in the latest round recorded for it. What is recorded as "never" is never taken in. -/
noncomputable def fading (r ν U₀ : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) : ℕ → ℝ
  | 0 => U₀
  | t + 1 => open Classical in (1 - r) * fading r ν U₀ e Δ t
      + ν * ∑ s ∈ range (t + 1), if (s : ℕ∞) + Δ s = t then e s else 0

/-- With finite latest rounds this is the register of `Veil.Stock2` (release 22). -/
theorem register_agrees (r ν U₀ : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) :
    reserve ν e (fun s => Δ s) t = Stock2.regR ν e Δ t ∧
      fading r ν U₀ e (fun s => Δ s) t = Stock2.regU r ν U₀ e Δ t := by
  constructor
  · rw [reserve, Stock2.regR]
    congr 1
    exact sum_congr rfl fun s _ => by congr 1; norm_cast
  · induction t with
    | zero => rfl
    | succ t ih =>
      rw [fading, Stock2.regU, ih]
      congr 2
      exact sum_congr rfl fun s _ => by congr 1; norm_cast

/-- (helper) A latest round at or after `t` is `t` itself or a later one, or never. -/
theorem split_latest (a : ℕ∞) (t : ℕ) (v : ℝ) : open Classical in
    (if (t : ℕ∞) ≤ a then v else 0) = (if a = t then v else 0) + if ((t + 1 : ℕ) : ℕ∞) ≤ a then v else 0 := by
  induction a with
  | top => simp
  | coe a =>
    norm_cast
    rcases lt_trichotomy a t with h | h | h
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), zero_add]

/-- (helper) An exposure moves from the reserve to the fading part when its latest round comes, and nothing is lost on
the way. -/
theorem register_moves (r ν U₀ : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (t : ℕ) :
    fading r ν U₀ e Δ (t + 1) + reserve ν e Δ (t + 1) = (1 - r) * fading r ν U₀ e Δ t + reserve ν e Δ t + ν * e t := by
  have h1 : reserve ν e Δ t + ν * e t =
      ν * ∑ s ∈ range (t + 1), open Classical in if (t : ℕ∞) ≤ s + Δ s then e s else 0 := by
    rw [reserve, sum_range_succ, ite_eq_left (le_self_add : (t : ℕ∞) ≤ t + Δ t)]; ring
  rw [sum_congr rfl fun s _ => split_latest (s + Δ s) t (e s), sum_add_distrib, mul_add] at h1
  rw [fading, reserve]
  push_cast at h1 ⊢
  linarith

/-- (helper) The fading part is at least `0`. -/
theorem fading_nonneg (r ν U₀ : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (hr1 : r ≤ 1) (hν : 0 ≤ ν) (he : ∀ s, 0 ≤ e s)
    (hU₀ : 0 ≤ U₀) (t : ℕ) : 0 ≤ fading r ν U₀ e Δ t := by
  induction t with
  | zero => exact hU₀
  | succ t ih =>
    rw [fading]
    refine add_nonneg (mul_nonneg (by linarith) ih) (mul_nonneg hν (sum_nonneg fun s _ => ?_))
    split_ifs; exacts [he s, le_rfl]

/-- **The register does not rise in a round that admits nothing (Proposition 11.4(d)),** with latest rounds that may
be "never". -/
theorem register_never_rises (r ν U₀ : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (t : ℕ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hν : 0 ≤ ν)
    (he : ∀ s, 0 ≤ e s) (hU₀ : 0 ≤ U₀) (het : e t = 0) :
    fading r ν U₀ e Δ (t + 1) + reserve ν e Δ (t + 1) ≤ fading r ν U₀ e Δ t + reserve ν e Δ t := by
  rw [register_moves, het]
  nlinarith [mul_nonneg hr0 (fading_nonneg r ν U₀ e Δ hr1 hν he hU₀ t)]

/-- (definition) What has landed before round `t` of the exposures whose latest round is `t` or later. -/
noncomputable def landed (L : ℕ → ℕ → ℝ) (Δ : ℕ → ℕ∞) (t : ℕ) : ℝ :=
  open Classical in ∑ s ∈ range t, if (t : ℕ∞) ≤ s + Δ s then ∑ j ∈ range t, L s j else 0

/-- **The register bounds the stock (Proposition 11.4(d)), with "never" among the latest rounds.** The exposure `e s`
admitted in round `s` adds `L s t ≥ 0` in round `t`, nothing outside the rounds `s` to `s + Δ s`, where `Δ s` may be
`⊤`, and at most `ν e s` in all. The stock starts at most at `U₀`, loses at least the share `r` a round, and takes in
what lands. Then it is at most the register. -/
theorem register_bounds_stock (X ϱ y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (r ν U₀ : ℝ)
    (hr0 : 0 ≤ r) (hϱ : ∀ t, r ≤ ϱ t ∧ ϱ t ≤ 1) (hX0 : 0 ≤ X 0) (hXU : X 0 ≤ U₀) (hL0 : ∀ s t, 0 ≤ L s t)
    (hLwin : ∀ s t : ℕ, t < s ∨ (s : ℕ∞) + Δ s < t → L s t = 0) (hLsum : ∀ s n, ∑ t ∈ range n, L s t ≤ ν * e s)
    (hy : ∀ t, y t = ∑ s ∈ range (t + 1), L s t) (hstep : ∀ t, X (t + 1) = (1 - ϱ t) * X t + y t) (t : ℕ) :
    0 ≤ X t ∧ X t ≤ fading r ν U₀ e Δ t + reserve ν e Δ t := by
  classical
  have hXn : ∀ t, 0 ≤ X t := by
    intro t
    induction t with
    | zero => exact hX0
    | succ t ih =>
      rw [hstep, hy]
      exact add_nonneg (mul_nonneg (by linarith [(hϱ t).2]) ih) (sum_nonneg fun s _ => hL0 s t)
  have hP0 : ∀ t, 0 ≤ landed L Δ t := fun t => sum_nonneg fun s _ => by
    split_ifs
    · exact sum_nonneg fun j _ => hL0 s j
    · exact le_rfl
  have hPR : ∀ t, landed L Δ t ≤ reserve ν e Δ t := by
    intro t
    rw [landed, reserve, mul_sum]
    refine sum_le_sum fun s _ => ?_
    split_ifs
    · exact hLsum s t
    · simp
  -- what had landed and what lands now, against what the register takes in
  have hkey : ∀ t, landed L Δ t + y t ≤
      ν * (∑ s ∈ range (t + 1), if (s : ℕ∞) + Δ s = t then e s else 0) + landed L Δ (t + 1) := by
    intro t
    have hP : landed L Δ t = ∑ s ∈ range (t + 1), if (t : ℕ∞) ≤ s + Δ s then ∑ j ∈ range t, L s j else 0 := by
      rw [landed, sum_range_succ, sum_eq_zero fun j hj => hLwin t j (Or.inl (mem_range.1 hj))]
      simp
    rw [hP, hy t, landed, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    by_cases h1 : (t : ℕ∞) ≤ s + Δ s
    · rw [split_latest (s + Δ s) t, add_right_comm]
      by_cases h2 : (s : ℕ∞) + Δ s = t
      · have h3 : ¬ ((t + 1 : ℕ) : ℕ∞) ≤ s + Δ s := by rw [h2]; norm_cast; omega
        rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right h3, ite_eq_right h3, add_zero, add_zero, ← sum_range_succ]
        exact hLsum s (t + 1)
      · have h3 : ((t + 1 : ℕ) : ℕ∞) ≤ s + Δ s := by
          push_cast
          exact Order.add_one_le_of_lt (lt_of_le_of_ne h1 (Ne.symm h2))
        rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left h3, ite_eq_left h3, zero_add, mul_zero, zero_add, add_comm,
          ← sum_range_succ]
    · have h3 : ¬ ((t + 1 : ℕ) : ℕ∞) ≤ s + Δ s := fun h => h1 (le_trans (by norm_cast; omega) h)
      have h4 : ¬ (s : ℕ∞) + Δ s = t := fun h => h1 h.ge
      rw [ite_eq_right h1, ite_eq_right h3, ite_eq_right h4, hLwin s t (Or.inr (not_le.1 h1))]
      simp
  have hinv : ∀ t, X t ≤ fading r ν U₀ e Δ t + landed L Δ t := by
    intro t
    induction t with
    | zero => simpa [fading, landed] using hXU
    | succ t ih =>
      rw [hstep, fading]
      have hq : 0 ≤ 1 - r := by linarith [(hϱ t).1, (hϱ t).2]
      have h1 : (1 - ϱ t) * X t ≤ (1 - r) * X t := by nlinarith [(hϱ t).1, hXn t]
      have h2 := mul_le_mul_of_nonneg_left ih hq
      have h3 : (1 - r) * landed L Δ t ≤ landed L Δ t := by nlinarith [hP0 t]
      have h4 := hkey t
      linarith
  exact ⟨hXn t, by linarith [hinv t, hPR t]⟩

/-- **The register gate keeps the stock below its threshold (Proposition 11.4(d)), with "never" among the latest
rounds.** If the gate admits a round's exposure only when the register then stays at most `x`, then
`0 ≤ X t ≤ U t + R t ≤ x` in every round. -/
theorem register_gate_keeps_below (X ϱ y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (r ν U₀ x : ℝ)
    (hr0 : 0 ≤ r) (hϱ : ∀ t, r ≤ ϱ t ∧ ϱ t ≤ 1) (hν : 0 ≤ ν) (he : ∀ s, 0 ≤ e s) (hX0 : 0 ≤ X 0) (hXU : X 0 ≤ U₀)
    (hU₀ : U₀ ≤ x) (hL0 : ∀ s t, 0 ≤ L s t)
    (hLwin : ∀ s t : ℕ, t < s ∨ (s : ℕ∞) + Δ s < t → L s t = 0) (hLsum : ∀ s n, ∑ t ∈ range n, L s t ≤ ν * e s)
    (hy : ∀ t, y t = ∑ s ∈ range (t + 1), L s t) (hstep : ∀ t, X (t + 1) = (1 - ϱ t) * X t + y t)
    (hgate : ∀ t, 0 < e t → fading r ν U₀ e Δ (t + 1) + reserve ν e Δ (t + 1) ≤ x) (t : ℕ) :
    0 ≤ X t ∧ X t ≤ fading r ν U₀ e Δ t + reserve ν e Δ t ∧ fading r ν U₀ e Δ t + reserve ν e Δ t ≤ x := by
  obtain ⟨h1, h2⟩ := register_bounds_stock X ϱ y L e Δ r ν U₀ hr0 hϱ hX0 hXU hL0 hLwin hLsum hy hstep t
  refine ⟨h1, h2, ?_⟩
  clear h1 h2
  induction t with
  | zero => simpa [fading, reserve] using hU₀
  | succ t ih =>
    rcases (he t).lt_or_eq with h | h
    · exact hgate t h
    · exact (register_never_rises r ν U₀ e Δ t hr0 ((hϱ 0).1.trans (hϱ 0).2) hν he (hX0.trans hXU) h.symm).trans ih

/-- **Work with no latest round has a lifetime cap (Proposition 11.4(d) with "never").** As long as the register stays
at most `x`, all the exposure ever admitted with the latest round "never" is at most `x / ν`, whatever recovers. -/
theorem never_is_a_cap (r ν U₀ x : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (hr1 : r ≤ 1) (hν : 0 < ν) (he : ∀ s, 0 ≤ e s)
    (hU₀ : 0 ≤ U₀) (hgate : ∀ t, fading r ν U₀ e Δ t + reserve ν e Δ t ≤ x) (T : ℕ) :
    ∑ s ∈ range T, (open Classical in if Δ s = ⊤ then e s else 0) ≤ x / ν := by
  classical
  have h1 : ∑ s ∈ range T, (if Δ s = ⊤ then e s else 0) ≤ ∑ s ∈ range T, if (T : ℕ∞) ≤ s + Δ s then e s else 0 := by
    refine sum_le_sum fun s _ => ?_
    by_cases h : Δ s = ⊤
    · simp [h]
    · rw [ite_eq_right h]; split_ifs; exacts [he s, le_rfl]
  rw [le_div_iff₀ hν, mul_comm]
  have h2 := hgate T
  rw [reserve] at h2
  linarith [mul_le_mul_of_nonneg_left h1 hν.le, fading_nonneg r ν U₀ e Δ hr1 hν.le he hU₀ T]

/-- **What is in motion when exposure stops (Proposition 11.4(c) with (d)), with "never" among the latest rounds.** If
nothing is admitted from round `n` on, the stock never rises above its level then by more than the register's reserve
`R n`. -/
theorem after_stop (X ϱ y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ∞) (ν : ℝ) (n : ℕ)
    (hϱ : ∀ t, 0 ≤ ϱ t ∧ ϱ t ≤ 1) (hX0 : 0 ≤ X 0) (hL0 : ∀ s t, 0 ≤ L s t)
    (hLwin : ∀ s t : ℕ, t < s ∨ (s : ℕ∞) + Δ s < t → L s t = 0) (hLsum : ∀ s n, ∑ t ∈ range n, L s t ≤ ν * e s)
    (hy : ∀ t, y t = ∑ s ∈ range (t + 1), L s t) (hstep : ∀ t, X (t + 1) = (1 - ϱ t) * X t + y t)
    (hstop : ∀ s, n ≤ s → e s = 0) (m : ℕ) (hm : n ≤ m) : X m ≤ X n + reserve ν e Δ n := by
  classical
  have hy0 : ∀ t, 0 ≤ y t := fun t => by rw [hy]; exact sum_nonneg fun s _ => hL0 s t
  have hXn : ∀ t, 0 ≤ X t := by
    intro t
    induction t with
    | zero => exact hX0
    | succ t ih => rw [hstep]; exact add_nonneg (mul_nonneg (by linarith [(hϱ t).2]) ih) (hy0 t)
  have h1 : ∀ m, n ≤ m → X m ≤ X n + ∑ j ∈ Ico n m, y j := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [sum_Ico_succ_top hm, hstep]; nlinarith [mul_nonneg (hϱ m).1 (hXn m)]
  have h2 : ∀ s, n ≤ s → ∀ t, L s t = 0 := fun s hs t => by
    have h3 := hLsum s (t + 1)
    rw [hstop s hs, mul_zero] at h3
    exact le_antisymm ((single_le_sum (fun j _ => hL0 s j) (mem_range.2 (Nat.lt_succ_self t))).trans h3) (hL0 s t)
  have h3 : ∀ j ∈ Ico n m, y j = ∑ s ∈ range n, L s j := fun j hj => by
    rw [hy]
    refine (sum_subset (fun s hs => mem_range.2 ?_) fun s _ hs => h2 s (not_lt.1 fun h => hs (mem_range.2 h)) j).symm
    have := mem_range.1 hs; have := mem_Ico.1 hj; omega
  refine (h1 m hm).trans (add_le_add_right ?_ _)
  rw [sum_congr rfl h3, sum_comm, reserve, mul_sum]
  refine sum_le_sum fun s _ => ?_
  by_cases h4 : (n : ℕ∞) ≤ s + Δ s
  · rw [ite_eq_left h4]
    refine le_trans ?_ (hLsum s m)
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.2 (mem_Ico.1 hj).2) fun j _ _ => hL0 s j
  · rw [ite_eq_right h4, mul_zero]
    refine (sum_eq_zero fun j hj => hLwin s j (Or.inr ((not_le.1 h4).trans_le ?_))).le
    exact_mod_cast (mem_Ico.1 hj).1

/-! ### 6. Exponential tails given every past (after Proposition 11.16) -/

/-- (helper) The constant `C = ∏ (k ≥ 1), 1 / (1 − r ^ k)` of the proof of Proposition 11.16(c) is finite for
`0 ≤ r < 1`. -/
theorem first_factor (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C, Tendsto (fun n => ∏ k ∈ range n, (1 - r ^ (k + 1))⁻¹) atTop (𝓝 C) ∧
      ∀ n, ∏ k ∈ range n, (1 - r ^ (k + 1))⁻¹ ≤ C := by
  have h1 : ∀ k, 0 < 1 - r ^ (k + 1) ∧ 1 - r ^ (k + 1) ≤ 1 := fun k =>
    ⟨by linarith [pow_lt_one₀ hr0 hr1 (by omega : k + 1 ≠ 0)], by linarith [pow_nonneg hr0 (k + 1)]⟩
  have h2 : Monotone fun n => ∏ k ∈ range n, (1 - r ^ (k + 1))⁻¹ := monotone_nat_of_le_succ fun n => by
    rw [prod_range_succ]
    exact le_mul_of_one_le_right (prod_nonneg fun k _ => (inv_pos.2 (h1 k).1).le) ((one_le_inv₀ (h1 n).1).2 (h1 n).2)
  have h3 : BddAbove (Set.range fun n => ∏ k ∈ range n, (1 - r ^ (k + 1))⁻¹) := by
    refine ⟨Real.exp (r * r ^ 0 / ((1 - r * r ^ 0) * (1 - r))), ?_⟩
    rintro _ ⟨n, rfl⟩
    have h4 := RecoveringIII.first_factor_le r r hr0 hr1 hr0 hr1 0 n
    rw [prod_range_zero, one_mul] at h4
    refine le_of_eq_of_le (prod_congr rfl fun k _ => ?_) h4
    rw [pow_succ']
  exact ⟨_, tendsto_atTop_ciSup h2 h3, fun n => le_ciSup h3 n⟩

/-- **Exponential tails given every past, without independence (the remark in the proof of Proposition 11.16(c)).**
Given every past, a dose exceeds `y` with chance at most `exp (−θ₀ y)`, for every `y ≥ 0`; the level loses at least
the share `1 − q` a round and starts empty; and the schedule `w` falls by no more than the factor `β > q` in a round.
Then a round's level exceeds `x` with chance at most `C exp (−θ₀ x / w t)`, with
`C = ∏ (k ≥ 1), 1 / (1 − (q / β) ^ k)`. -/
theorem tail_given_every_past [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W X : ℕ → Ω → ℝ)
    (x q β θ₀ : ℝ) (hw : ∀ t, 0 < w t) (hq0 : 0 ≤ q) (hqβ : q < β) (hθ₀ : 0 < θ₀)
    (hW : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω}|F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ₀ * y)))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0) (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ q * X t ω + w t * W t ω)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) :
    ∃ C, Tendsto (fun n => ∏ k ∈ range n, (1 - (q / β) ^ (k + 1))⁻¹) atTop (𝓝 C) ∧
      ∀ t, μ.real {ω | x < X (t + 1) ω} ≤ C * Real.exp (-(θ₀ * x / w t)) := by
  have hβ : 0 < β := hq0.trans_lt hqβ
  obtain ⟨C, hC, hle⟩ := first_factor (q / β) (div_nonneg hq0 hβ.le) ((div_lt_one hβ).2 hqβ)
  refine ⟨C, hC, fun t => ?_⟩
  have h1 := RecoveringIII.critical_tail F w W q β θ₀ hw hq0 hqβ hθ₀ hW htail hβw (x / w t) t
  have h2 : μ.real {ω | x < X (t + 1) ω} ≤ μ.real {ω | x / w t < RecoveringIII.carried q w W (t + 1) ω / w t} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [RecoveringIII.le_carried (μ := μ) q hq0 w W X hX0 hX] with ω h3 h4
    exact (div_lt_div_iff_of_pos_right (hw t)).2 (lt_of_lt_of_le h4 (h3 (t + 1)))
  refine h2.trans (h1.trans ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (hle t) (Real.exp_pos _).le

/-- **Only finitely many crossings, without independence (the same remark).** If moreover the doses are at least `0`,
`β < 1`, and `∑ exp (−θ₀ x / w t)` is finite, the chances of being above `x` have a finite sum, and almost surely the
level is above `x` in only finitely many rounds. It is enough that the schedule falls by no more than `β` from some
round on. -/
theorem finitely_often_given_every_past [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ)
    (W X : ℕ → Ω → ℝ) (x q β θ₀ : ℝ) (hx : 0 < x) (hw : ∀ t, 0 < w t) (hq0 : 0 ≤ q) (hqβ : q < β) (hβ1 : β < 1)
    (hθ₀ : 0 < θ₀) (hW : ∀ t, Measurable[F (t + 1)] (W t)) (hW0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω)
    (htail : ∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω}|F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ₀ * y)))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0) (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ q * X t ω + w t * W t ω)
    (hβw : ∀ᶠ t in atTop, β * w t ≤ w (t + 1))
    (hsum : ∑' t, ENNReal.ofReal (Real.exp (-(θ₀ * x / w t))) ≠ ∞) :
    ∑' t, μ {ω | x < X t ω} ≠ ∞ ∧ ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, X t ω ≤ x := by
  have hβ : 0 < β := hq0.trans_lt hqβ
  obtain ⟨S, hS⟩ := eventually_atTop.1 hβw
  set v := RecoveringIII.envelope β w with hv
  have hwv : ∀ t, w t ≤ v t := RecoveringIII.le_envelope β w
  obtain ⟨C, -, hC⟩ := tail_given_every_past F v W X x q β θ₀ (fun t => (hw t).trans_le (hwv t)) hq0 hqβ hθ₀ hW htail
    hX0 (fun t => by
      filter_upwards [hX t, hW0 t] with ω h1 h2
      exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_right (hwv t) h2) _)) fun t => le_max_right _ _
  have hfin : ∑' t, μ {ω | x < X t ω} ≠ ∞ := by
    rw [← Summable.sum_add_tsum_nat_add' (k := 1) CompleteLattice.summable]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun _ _ => measure_ne_top μ _, ?_⟩
    have h1 : ∀ t, μ {ω | x < X (t + 1) ω} ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(θ₀ * x / v t))) := by
      intro t
      rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, ← ofReal_measureReal (μ := μ)]
      exact ENNReal.ofReal_le_ofReal (hC t)
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h1)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (RecoveringIII.envelope_series β _ hβ hβ1 (mul_pos hθ₀ hx) w hw S hS hsum)
  exact ⟨hfin, (ae_eventually_notMem hfin).mono fun ω h1 => h1.mono fun t h2 => not_lt.1 h2⟩

/-! ### 7. Doses with a bound on a moment (after Proposition 11.16) -/

/-- (helper) Minkowski's inequality, round by round: the level over its work has a moment of order `a` of at most
`(M ^ (1 / a) / (1 − q / β)) ^ a`. -/
theorem moment_of_level (w : ℕ → ℝ≥0) (W X : ℕ → Ω → ℝ≥0) (q β M : ℝ≥0) (a : ℝ) (ha : 1 ≤ a)
    (hw : ∀ t, 0 < w t) (hqβ : q < β) (hW : ∀ t, Measurable (W t)) (hXm : ∀ t, Measurable (X t))
    (hM : ∀ t, ∫⁻ ω, (W t ω : ℝ≥0∞) ^ a ∂μ ≤ M) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ q * X t ω + w t * W t ω) (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    (∫⁻ ω, ((X (t + 1) ω / w t : ℝ≥0) : ℝ≥0∞) ^ a ∂μ) ^ (1 / a) ≤ ((M ^ (1 / a) / (1 - q / β) : ℝ≥0) : ℝ≥0∞) := by
  have ha0 : 0 < a := one_pos.trans_le ha
  have hβ : 0 < β := (zero_le).trans_lt hqβ
  have hr : q / β < 1 := (div_lt_one hβ).2 hqβ
  have hs : 0 < 1 - q / β := tsub_pos_of_lt hr
  have hWn : ∀ t, (∫⁻ ω, (W t ω : ℝ≥0∞) ^ a ∂μ) ^ (1 / a) ≤ ((M ^ (1 / a) : ℝ≥0) : ℝ≥0∞) := fun t => by
    rw [ENNReal.coe_rpow_of_nonneg _ (by positivity)]
    exact ENNReal.rpow_le_rpow (hM t) (by positivity)
  induction t with
  | zero =>
    refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)) ((hWn 0).trans ?_)
    · filter_upwards [hX0, hX 0] with ω h1 h2
      refine ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 ?_) ha0.le
      rw [div_le_iff₀ (hw 0), mul_comm]
      simpa [h1] using h2
    · exact ENNReal.coe_le_coe.2 (le_div_self zero_le hs tsub_le_self)
  | succ t ih =>
    have h1 : ∀ᵐ ω ∂μ, ((X (t + 1 + 1) ω / w (t + 1) : ℝ≥0) : ℝ≥0∞) ≤
        ((fun ω => ((q / β : ℝ≥0) : ℝ≥0∞) * ((X (t + 1) ω / w t : ℝ≥0) : ℝ≥0∞)) + fun ω => (W (t + 1) ω : ℝ≥0∞)) ω := by
      filter_upwards [hX (t + 1)] with ω h2
      simp only [Pi.add_apply]
      norm_cast
      have h3 := hw t
      have h4 := hw (t + 1)
      rw [div_le_iff₀ h4]
      refine h2.trans ?_
      rw [add_mul]
      refine add_le_add ?_ (mul_comm _ _).le
      have h5 : q * X (t + 1) ω = q / β * (X (t + 1) ω / w t) * (β * w t) := by field_simp
      rw [h5]
      exact mul_le_mul_right (hβw t) _
    refine le_trans (ENNReal.rpow_le_rpow (lintegral_mono_ae (h1.mono fun ω h2 => ENNReal.rpow_le_rpow h2 ha0.le))
      (by positivity)) ?_
    refine (ENNReal.lintegral_Lp_add_le (((hXm (t + 1)).div_const _).coe_nnreal_ennreal.const_mul _).aemeasurable
      (hW (t + 1)).coe_nnreal_ennreal.aemeasurable ha).trans ?_
    have h2 : (∫⁻ ω, (((q / β : ℝ≥0) : ℝ≥0∞) * ((X (t + 1) ω / w t : ℝ≥0) : ℝ≥0∞)) ^ a ∂μ) ^ (1 / a) =
        ((q / β : ℝ≥0) : ℝ≥0∞) * (∫⁻ ω, ((X (t + 1) ω / w t : ℝ≥0) : ℝ≥0∞) ^ a ∂μ) ^ (1 / a) := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ ha0.le]
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ha0.le ENNReal.coe_ne_top),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, mul_one_div_cancel ha0.ne',
        ENNReal.rpow_one]
    rw [h2]
    refine (add_le_add (mul_le_mul' le_rfl ih) (hWn (t + 1))).trans ?_
    norm_cast
    have h3 : q / β + (1 - q / β) = 1 := add_tsub_cancel_of_le hr.le
    calc q / β * (M ^ (1 / a) / (1 - q / β)) + M ^ (1 / a) =
          (q / β + (1 - q / β)) * (M ^ (1 / a) / (1 - q / β)) := by
            rw [add_mul, mul_div_cancel₀ _ hs.ne']
      _ ≤ _ := by rw [h3, one_mul]

/-- **A bound on a moment (after Proposition 11.16).** For some `a ≥ 1` every dose has `E[W t ^ a] ≤ M`, as it has
when this holds given every past (`mean_of_cond`). The level loses at least the share `1 − q` a round and starts
empty, and the schedule falls by no more than the factor `β > q`. Then a round's level exceeds `x` with chance at most
`M (w t / ((1 − q / β) x)) ^ a`. -/
theorem moment_round (w : ℕ → ℝ≥0) (W X : ℕ → Ω → ℝ≥0) (x q β M : ℝ≥0) (a : ℝ) (ha : 1 ≤ a)
    (hx : 0 < x) (hw : ∀ t, 0 < w t) (hqβ : q < β) (hW : ∀ t, Measurable (W t)) (hXm : ∀ t, Measurable (X t))
    (hM : ∀ t, ∫⁻ ω, (W t ω : ℝ≥0∞) ^ a ∂μ ≤ M) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ q * X t ω + w t * W t ω) (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    μ {ω | x < X (t + 1) ω} ≤ ((M * (w t / ((1 - q / β) * x)) ^ a : ℝ≥0) : ℝ≥0∞) := by
  have ha0 : 0 < a := one_pos.trans_le ha
  have hβ : 0 < β := (zero_le).trans_lt hqβ
  have hs : 0 < 1 - q / β := tsub_pos_of_lt ((div_lt_one hβ).2 hqβ)
  have h1 := moment_of_level w W X q β M a ha hw hqβ hW hXm hM hX0 hX hβw t
  have h2 : ∫⁻ ω, ((X (t + 1) ω / w t : ℝ≥0) : ℝ≥0∞) ^ a ∂μ ≤ ((M / (1 - q / β) ^ a : ℝ≥0) : ℝ≥0∞) := by
    have h3 := ENNReal.rpow_le_rpow h1 ha0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel ha0.ne', ENNReal.rpow_one, ← ENNReal.coe_rpow_of_nonneg _ ha0.le,
      NNReal.div_rpow, ← NNReal.rpow_mul, one_div_mul_cancel ha0.ne', NNReal.rpow_one] at h3
    exact h3
  have h3 : 0 < (x / w t) ^ a := NNReal.rpow_pos (div_pos hx (hw t))
  have h4 := meas_ge_le_lintegral_div (μ := μ) (f := fun ω => ((X (t + 1) ω / w t : ℝ≥0) : ℝ≥0∞) ^ a)
    (((hXm (t + 1)).div_const _).coe_nnreal_ennreal.pow_const a).aemeasurable (ε := (((x / w t) ^ a : ℝ≥0) : ℝ≥0∞))
    (ENNReal.coe_ne_zero.2 h3.ne') ENNReal.coe_ne_top
  refine (measure_mono fun ω h5 => ?_).trans (h4.trans ((ENNReal.div_le_div_right h2 _).trans ?_))
  · simp only [Set.mem_ofPred_eq]
    rw [ENNReal.coe_rpow_of_nonneg _ ha0.le]
    exact ENNReal.rpow_le_rpow (ENNReal.coe_le_coe.2 (div_le_div_of_nonneg_right (le_of_lt h5) zero_le)) ha0.le
  · rw [← ENNReal.coe_div h3.ne']
    refine ENNReal.coe_le_coe.2 (le_of_eq ?_)
    rw [NNReal.div_rpow, NNReal.div_rpow, NNReal.mul_rpow]
    have h6 : 0 < (w t) ^ a := NNReal.rpow_pos (hw t)
    have h7 : 0 < x ^ a := NNReal.rpow_pos hx
    have h8 : 0 < (1 - q / β) ^ a := NNReal.rpow_pos hs
    field_simp

/-- **The chance of ever crossing under a bound on a moment (after Proposition 11.16).** It is at most a constant
times the sum of the `w t ^ a`, and nothing is asked of how the rounds depend on each other. -/
theorem moment_ever (w : ℕ → ℝ≥0) (W X : ℕ → Ω → ℝ≥0) (x q β M : ℝ≥0) (a : ℝ) (ha : 1 ≤ a)
    (hx : 0 < x) (hw : ∀ t, 0 < w t) (hqβ : q < β) (hW : ∀ t, Measurable (W t)) (hXm : ∀ t, Measurable (X t))
    (hM : ∀ t, ∫⁻ ω, (W t ω : ℝ≥0∞) ^ a ∂μ ≤ M) (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ q * X t ω + w t * W t ω) (hβw : ∀ t, β * w t ≤ w (t + 1)) :
    μ {ω | ∃ t, x < X t ω} ≤ ((M / ((1 - q / β) * x) ^ a : ℝ≥0) : ℝ≥0∞) * ∑' t, ((w t ^ a : ℝ≥0) : ℝ≥0∞) := by
  have h1 : μ {ω | ∃ t, x < X t ω} ≤ μ (⋃ t, {ω | x < X (t + 1) ω}) := by
    refine measure_mono_ae ?_
    filter_upwards [hX0] with ω h2 ⟨t, h3⟩
    cases t with
    | zero => rw [h2] at h3; exact absurd h3 (not_lt.2 zero_le)
    | succ t => exact Set.mem_iUnion.2 ⟨t, h3⟩
  refine h1.trans ((measure_iUnion_le _).trans ?_)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun t => (moment_round w W X x q β M a ha hx hw hqβ hW hXm hM hX0 hX hβw t).trans ?_
  rw [← ENNReal.coe_mul, NNReal.div_rpow, mul_div_assoc', mul_div_right_comm]

/-- (helper) A bound on the mean given the past is a bound on the mean. -/
theorem mean_of_cond {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (U : Ω → ℝ≥0∞) (c : ℝ≥0∞) (h : μ⁻[U|m] ≤ᵐ[μ] fun _ => c) : ∫⁻ ω, U ω ∂μ ≤ c := by
  rw [← lintegral_condLExp hm μ U]
  exact (lintegral_mono_ae h).trans_eq (by rw [lintegral_const, measure_univ, mul_one])

/-- (helper) The total of the work `c / (t + n)` has no bound. -/
theorem total_unbounded (c : ℝ≥0) (hc : 0 < c) (n : ℕ) : ¬ Summable fun t : ℕ => c / ((t : ℝ≥0) + n) := by
  intro h
  have h1 : Summable fun t : ℕ => (((t + n : ℕ) : ℝ≥0))⁻¹ := by
    refine (h.mul_left c⁻¹).congr fun t => ?_
    push_cast
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have h3 := (NNReal.summable_nat_add_iff (f := fun m : ℕ => ((m : ℝ≥0))⁻¹) n).1 h1
  exact lt_irrefl _ (NNReal.summable_rpow_inv.1 (by simpa using h3 : Summable fun m : ℕ => ((m : ℝ≥0) ^ (1 : ℝ))⁻¹))

/-- **Work like `c / (t + n)` will do (after Proposition 11.16).** For `a > 1` and every tolerance `ε > 0` there is a
`c₀ > 0` such that for every `c ≤ c₀`, and every `n` large enough for the condition on the schedule (`β (n + 1) ≤ n`),
the work `c / (t + n)` keeps the chance of ever exceeding `x` at most `ε`, for every such process of doses; and its
total has no bound. -/
theorem moment_schedule (x q β M ε : ℝ≥0) (a : ℝ) (ha : 1 < a) (hx : 0 < x) (hqβ : q < β) (hε : 0 < ε) :
    ∃ c₀ : ℝ≥0, 0 < c₀ ∧ ∀ c : ℝ≥0, 0 < c → c ≤ c₀ → ∀ n : ℕ, β * (n + 1) ≤ n →
      (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) (W X : ℕ → Ω → ℝ≥0), (∀ t, Measurable (W t)) →
        (∀ t, Measurable (X t)) → (∀ t, ∫⁻ ω, (W t ω : ℝ≥0∞) ^ a ∂μ ≤ M) → (∀ᵐ ω ∂μ, X 0 ω = 0) →
        (∀ t : ℕ, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ q * X t ω + c / (t + n) * W t ω) → μ {ω | ∃ t, x < X t ω} ≤ ε) ∧
      ¬ Summable fun t : ℕ => c / ((t : ℝ≥0) + n) := by
  have ha0 : 0 < a := one_pos.trans ha
  have hβ : 0 < β := (zero_le).trans_lt hqβ
  set K : ℝ≥0 := M / ((1 - q / β) * x) ^ a with hK
  set S : ℝ≥0 := ∑' m : ℕ, ((m : ℝ≥0) ^ a)⁻¹ with hS
  have hsum : Summable fun m : ℕ => ((m : ℝ≥0) ^ a)⁻¹ := NNReal.summable_rpow_inv.2 ha
  refine ⟨(ε / (K * S + 1)) ^ (1 / a), NNReal.rpow_pos (by positivity), fun c hc hcc n hn => ⟨?_, ?_⟩⟩
  · intro Ω _ μ W X hW hXm hM hX0 hX
    have hn0 : 0 < (n : ℝ≥0) := lt_of_lt_of_le (mul_pos hβ (by positivity)) hn
    have h1 := moment_ever (μ := μ) (fun t : ℕ => c / ((t : ℝ≥0) + n)) W X x q β M a ha.le hx (fun t => by positivity)
      hqβ hW hXm hM hX0 hX fun t => by
        have h2 : β * ((t : ℝ≥0) + 1 + n) ≤ t + n := by
          have h3 : β ≤ 1 := by
            by_contra h4
            have h5 : (n : ℝ≥0) + 1 ≤ β * (n + 1) := le_mul_of_one_le_left zero_le (not_le.1 h4).le
            exact absurd (h5.trans hn) (not_le.2 (lt_add_one _))
          calc β * ((t : ℝ≥0) + 1 + n) = β * t + β * (n + 1) := by ring
            _ ≤ 1 * t + n := add_le_add (mul_le_mul_left h3 _) hn
            _ = t + n := by rw [one_mul]
        push_cast
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        calc β * c * ((t : ℝ≥0) + 1 + n) = c * (β * (t + 1 + n)) := by ring
          _ ≤ c * (t + n) := mul_le_mul_right h2 _
    refine h1.trans ?_
    have h2 : ∑' t : ℕ, (((c / ((t : ℝ≥0) + n)) ^ a : ℝ≥0) : ℝ≥0∞) ≤ ((c ^ a * S : ℝ≥0) : ℝ≥0∞) := by
      have h3 : ∀ t : ℕ, (((c / ((t : ℝ≥0) + n)) ^ a : ℝ≥0) : ℝ≥0∞) =
          ((c ^ a : ℝ≥0) : ℝ≥0∞) * (((((t + n : ℕ) : ℝ≥0) ^ a)⁻¹ : ℝ≥0) : ℝ≥0∞) := fun t => by
        rw [← ENNReal.coe_mul, NNReal.div_rpow, div_eq_mul_inv]; push_cast; rfl
      simp_rw [h3]
      rw [ENNReal.tsum_mul_left, ENNReal.coe_mul, hS, ENNReal.coe_tsum hsum]
      refine mul_le_mul' le_rfl ?_
      exact tsum_comp_le_tsum_of_injective (add_left_injective n) fun m : ℕ => ((((m : ℝ≥0) ^ a)⁻¹ : ℝ≥0) : ℝ≥0∞)
    refine (mul_le_mul' le_rfl h2).trans ?_
    rw [← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.2 ?_
    have h4 : c ^ a ≤ ε / (K * S + 1) := by
      have h5 := NNReal.rpow_le_rpow hcc ha0.le
      rwa [← NNReal.rpow_mul, one_div_mul_cancel ha0.ne', NNReal.rpow_one] at h5
    calc K * (c ^ a * S) = c ^ a * (K * S) := by ring
      _ ≤ ε / (K * S + 1) * (K * S + 1) := mul_le_mul' h4 le_self_add
      _ = ε := div_mul_cancel₀ _ (by positivity)
  · exact total_unbounded c hc n

/-- (helper) For what is independent of the past, a bound on the mean is a bound given every past. -/
theorem cond_of_indep {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (hm' : m' ≤ mΩ) (hind : Indep m' m μ) (U : Ω → ℝ≥0∞) (hU : Measurable[m'] U) (c : ℝ≥0∞)
    (h : ∫⁻ ω, U ω ∂μ ≤ c) : μ⁻[U|m] ≤ᵐ[μ] fun _ => c := by
  refine ae_le_of_ae_le_trim (hm := hm) (ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (measurable_condLExp _ _ _) fun A hA _ => ?_)
  rw [setLIntegral_trim hm (measurable_condLExp _ _ _) hA, setLIntegral_condLExp hm μ _ hA,
    setLIntegral_trim hm measurable_const hA, setLIntegral_const]
  have h1 := lintegral_mul_indicator_eq_lintegral_mul_lintegral_indicator hm' 1 (hm A hA)
    (indepSets_of_indepSets_of_le_right ((Indep_iff_IndepSets m' m μ).1 hind)
      ((Set.singleton_subset_iff (s := {S | MeasurableSet[m] S})).2 hA)) hU
  have h2 : ∫⁻ ω, U ω * A.indicator (fun _ => 1) ω ∂μ = ∫⁻ ω in A, U ω ∂μ := by
    rw [← lintegral_indicator (hm A hA)]
    refine lintegral_congr fun ω => ?_
    by_cases h3 : ω ∈ A <;> simp [h3]
  rw [← h2, h1, lintegral_indicator_const (hm A hA), one_mul]
  exact mul_le_mul' h le_rfl

/-- (definition) The law of a rare dose: `B` with chance `p`, and `0` otherwise. -/
noncomputable def rare (p B : ℝ≥0) : Measure ℝ≥0 :=
  (p : ℝ≥0∞) • Measure.dirac B + ((1 - p : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0

/-- (helper) It is a law, its moment of order `a` is `p B ^ a`, and `B` has chance at least `p`. -/
theorem rare_facts (p B : ℝ≥0) (hp : p ≤ 1) (a : ℝ) (ha : 0 < a) :
    IsProbabilityMeasure (rare p B) ∧ ∫⁻ y, (y : ℝ≥0∞) ^ a ∂rare p B = p * (B : ℝ≥0∞) ^ a ∧
      (p : ℝ≥0∞) ≤ rare p B {B} := by
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp only [rare, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le hp, ENNReal.coe_one]
  · rw [rare, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    simp [ha]
  · simp [rare]

/-- (definition) What the doses of the rounds before `t` show. -/
def shown : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ≥0)) where
  seq t := ⨆ i ∈ Set.Iio t, MeasurableSpace.comap (fun ω : ℕ → ℝ≥0 => ω i) inferInstance
  mono' _ _ h := biSup_mono fun _ hi => lt_of_lt_of_le hi h
  le' _ := iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

/-- (helper) A capped series is finite only if the schedule's is. -/
theorem summable_of_capped (w : ℕ → ℝ≥0) (x M : ℝ≥0) (a : ℝ) (hx : 0 < x) (hM : 0 < M)
    (h : Summable fun t => min 1 (M * (w t / (2 * x)) ^ a)) : Summable fun t => w t ^ a := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((NNReal.tendsto_atTop_zero_of_summable h).eventually (gt_mem_nhds one_pos))
  have h2 : Summable fun t => M * (w t / (2 * x)) ^ a := by
    refine (NNReal.summable_nat_add_iff N).1 (((NNReal.summable_nat_add_iff N).2 h).congr fun t => ?_)
    have h3 := hN (t + N) (Nat.le_add_left N t)
    rcases le_total 1 (M * (w (t + N) / (2 * x)) ^ a) with h4 | h4
    · rw [min_eq_left h4] at h3; exact absurd h3 (lt_irrefl _)
    · exact min_eq_right h4
  refine (h2.mul_left ((2 * x) ^ a / M)).congr fun t => ?_
  have h3 : 0 < (2 * x) ^ a := NNReal.rpow_pos (by positivity)
  rw [NNReal.div_rpow, ← mul_assoc, div_mul_cancel₀ _ hM.ne', mul_div_cancel₀ _ h3.ne']

/-- **No schedule can do without the finite sum (after Proposition 11.16).** If `∑ w t ^ a` is infinite, there are
doses, independent over the rounds, whose moment of order `a` given every past is at most `M`, and under which every
level that counts at least the round's own harm exceeds `x` in infinitely many rounds, almost surely. -/
theorem moment_sum_needed (w : ℕ → ℝ≥0) (x M : ℝ≥0) (a : ℝ) (ha : 0 < a) (hx : 0 < x) (hM : 0 < M) (hw : ∀ t, 0 < w t)
    (hsum : ¬ Summable fun t => w t ^ a) :
    ∃ (μ : Measure (ℕ → ℝ≥0)) (_ : IsProbabilityMeasure μ), iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ≥0) => ω t) μ ∧
      (∀ t, Measurable[shown (t + 1)] fun ω : ℕ → ℝ≥0 => ω t) ∧
      (∀ t, μ⁻[fun ω => (ω t : ℝ≥0∞) ^ a|shown t] ≤ᵐ[μ] fun _ => (M : ℝ≥0∞)) ∧
      ∀ X : ℕ → (ℕ → ℝ≥0) → ℝ≥0, (∀ t ω, w t * ω t ≤ X (t + 1) ω) → ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  set B : ℕ → ℝ≥0 := fun t => 2 * x / w t with hB
  set p : ℕ → ℝ≥0 := fun t => min 1 (M * (w t / (2 * x)) ^ a) with hp
  have hB0 : ∀ t, 0 < B t := fun t => div_pos (by positivity) (hw t)
  have hP : ∀ t, IsProbabilityMeasure (rare (p t) (B t)) := fun t => (rare_facts (p t) (B t) (min_le_left _ _) a ha).1
  set μ : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun t => rare (p t) (B t) with hμ
  have hind : iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ≥0) => ω t) μ :=
    iIndepFun_infinitePi (P := fun t => rare (p t) (B t)) (X := fun _ y => y) fun _ => measurable_id
  have hlaw : ∀ t, μ.map (fun ω : ℕ → ℝ≥0 => ω t) = rare (p t) (B t) := fun t =>
    Measure.infinitePi_map_eval (μ := fun t => rare (p t) (B t)) t
  have hmean : ∀ t, ∫⁻ ω, (ω t : ℝ≥0∞) ^ a ∂μ ≤ M := by
    intro t
    have h1 : ∫⁻ ω, (ω t : ℝ≥0∞) ^ a ∂μ = ∫⁻ y, (y : ℝ≥0∞) ^ a ∂rare (p t) (B t) := by
      rw [← hlaw t, lintegral_map (measurable_coe_nnreal_ennreal.pow_const a) (measurable_pi_apply t)]
    rw [h1, (rare_facts (p t) (B t) (min_le_left _ _) a ha).2.1, ← ENNReal.coe_rpow_of_nonneg _ ha.le,
      ← ENNReal.coe_mul]
    refine ENNReal.coe_le_coe.2 ((mul_le_mul_left (min_le_right _ _) _).trans (le_of_eq ?_))
    rw [mul_assoc, ← NNReal.mul_rpow]
    have h2 := hw t
    have h3 : w t / (2 * x) * B t = 1 := by rw [hB]; field_simp
    rw [h3, NNReal.one_rpow, mul_one]
  refine ⟨μ, inferInstance, hind, fun t => ?_, fun t => ?_, fun X hX => ?_⟩
  · have h1 : MeasurableSpace.comap (fun ω : ℕ → ℝ≥0 => ω t) inferInstance ≤ shown (t + 1) :=
      le_iSup₂_of_le t (Set.mem_Iio.2 (Nat.lt_succ_self t)) le_rfl
    exact (comap_measurable _).mono h1 le_rfl
  · have h1 := indep_iSup_of_disjoint (fun i : ℕ => (measurable_pi_apply i).comap_le) hind.iIndep
      (S := ({t} : Set ℕ)) (T := Set.Iio t) (by simp)
    rw [_root_.iSup_singleton] at h1
    refine cond_of_indep (shown.le t) (measurable_pi_apply t).comap_le h1 _ ?_ _ (hmean t)
    exact measurable_coe_nnreal_ennreal.pow_const a |>.comp (comap_measurable _)
  · set E : ℕ → Set (ℕ → ℝ≥0) := fun t => (fun ω => ω t) ⁻¹' {B t} with hE
    have hEm : ∀ t, MeasurableSet (E t) := fun t => measurable_pi_apply t (measurableSet_singleton _)
    have hEind : iIndepSet E μ := by
      rw [iIndepSet_iff_meas_biInter hEm]
      exact fun J => hind.meas_biInter fun i _ => ⟨{B i}, measurableSet_singleton _, rfl⟩
    have hEp : ∀ t, (p t : ℝ≥0∞) ≤ μ (E t) := fun t => by
      rw [hE, ← Measure.map_apply (measurable_pi_apply t) (measurableSet_singleton _), hlaw t]
      exact (rare_facts (p t) (B t) (min_le_left _ _) a ha).2.2
    have hp_top : ∑' t, (p t : ℝ≥0∞) = ∞ := by
      rw [ENNReal.tsum_coe_eq_top_iff_not_summable_coe, NNReal.summable_coe]
      exact fun h => hsum (summable_of_capped w x M a hx hM h)
    have h1 := measure_limsup_eq_one hEm hEind (top_unique (hp_top.symm.le.trans (tsum_le_tsum hEp)))
    have h2 : ∀ᵐ ω ∂μ, ω ∈ limsup E atTop :=
      (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hEm)).2 h1
    filter_upwards [h2] with ω h3
    rw [mem_limsup_iff_frequently_mem] at h3
    refine (tendsto_add_atTop_nat 1).frequently (h3.mono fun t h4 => lt_of_lt_of_le ?_ (hX t ω))
    have h5 : ω t = B t := h4
    have h6 := hw t
    rw [h5, hB]
    calc x < 2 * x := lt_mul_of_one_lt_left hx one_lt_two
      _ = w t * (2 * x / w t) := by field_simp

/-! ### 8. Rounds at their worst that keep coming (after Proposition 11.24) -/

/-- (helper) A lower bound on every event of the past is a lower bound on the conditional chance. -/
theorem cond_ge_of_sets {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (B : Set Ω) (hB : MeasurableSet B) (c : ℝ) (h : ∀ A, MeasurableSet[m] A → c * μ.real A ≤ μ.real (A ∩ B)) :
    ∀ᵐ ω ∂μ, c ≤ (μ⟦B|m⟧) ω := by
  have hi : Integrable (B.indicator fun _ => (1 : ℝ)) μ := (integrable_const _).indicator hB
  refine ae_le_of_ae_le_trim (hm := hm) (ae_le_of_forall_setIntegral_le (f := fun _ => c) (integrable_const _)
    (integrable_condExp.trim hm stronglyMeasurable_condExp) fun A hA _ => ?_)
  rw [← setIntegral_trim hm stronglyMeasurable_const hA, ← setIntegral_trim hm stronglyMeasurable_condExp hA,
    setIntegral_condExp hm hi hA, setIntegral_const, smul_eq_mul, mul_comm, setIntegral_indicator hB,
    setIntegral_const, smul_eq_mul, mul_one]
  exact h A hA

/-- (helper) Given every past, `k` such rounds in a row come with chance at least the `k`-th power of the last bound.
-/
theorem run_chance [IsFiniteMeasure μ] (F : Filtration ℕ mΩ) (E : ℕ → Set Ω) (hE : ∀ t, MeasurableSet[F (t + 1)] (E t))
    (f : ℕ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hf : Antitone f) (hchance : ∀ t, ∀ᵐ ω ∂μ, f t ≤ (μ⟦E t|F t⟧) ω) (s : ℕ)
    (A : Set Ω) (hA : MeasurableSet[F s] A) (n : ℕ) : ∀ k ≤ n,
      MeasurableSet[F (s + k)] (A ∩ {ω | ∀ i < k, ω ∈ E (s + i)}) ∧
      f (s + n) ^ k * μ.real A ≤ μ.real (A ∩ {ω | ∀ i < k, ω ∈ E (s + i)}) := by
  intro k
  induction k with
  | zero => intro _; simpa using hA
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : A ∩ {ω | ∀ i < k + 1, ω ∈ E (s + i)} = A ∩ {ω | ∀ i < k, ω ∈ E (s + i)} ∩ E (s + k) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
      refine and_congr_right fun _ => ⟨fun h => ⟨fun i hi => h i (by omega), h k (by omega)⟩, fun h i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h4 | h4
      · exact h.1 i h4
      · rw [h4]; exact h.2
    rw [h3]
    refine ⟨(F.mono (Nat.le_succ _) _ h1).inter (hE (s + k)), ?_⟩
    have h4 := JoinedLaw.cond_ge_set (μ := μ) (F.le (s + k)) (C := Set.univ) (F.le _ _ (hE (s + k)))
      ((hchance (s + k)).mono fun ω h _ => h) h1 (Set.subset_univ _)
    refine le_trans ?_ h4
    calc f (s + n) ^ (k + 1) * μ.real A = f (s + n) * (f (s + n) ^ k * μ.real A) := by ring
      _ ≤ f (s + k) * μ.real (A ∩ {ω | ∀ i < k, ω ∈ E (s + i)}) :=
          mul_le_mul (hf (by omega)) h2 (mul_nonneg (pow_nonneg (hf0 _) _) measureReal_nonneg) (hf0 _)

/-- **Rounds at their worst that keep coming (after Proposition 11.24).** `E t` is that in round `t` the gate is down
and the round at its worst: it recovers at most the share `ϱ` and adds at least `b`. Nothing is asked of the other
rounds but that no level is negative. Given every past `E t` has chance at least `f t`, which never rises. If `N` such
rounds in a row are enough, `b (1 + q + … + q ^ (N − 1)) > x` with `q = 1 − ϱ`, and `∑ f t ^ N` is infinite, the level
almost surely exceeds `x`, in infinitely many rounds. -/
theorem worst_rounds_cross [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F (t + 1)] (E t)) (f : ℕ → ℝ) (hf0 : ∀ t, 0 ≤ f t) (hf : Antitone f)
    (hchance : ∀ t, ∀ᵐ ω ∂μ, f t ≤ (μ⟦E t|F t⟧) ω) (X : ℕ → Ω → ℝ) (ϱ b x : ℝ) (hϱ : ϱ ≤ 1) (hx : 0 ≤ x)
    (hX0 : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ X t ω) (hX : ∀ᵐ ω ∂μ, ∀ t, ω ∈ E t → (1 - ϱ) * X t ω + b ≤ X (t + 1) ω) (N : ℕ)
    (hN : x < b * JoinedLaw.wSum (1 - ϱ) N) (hsum : ¬ Summable fun t => f t ^ N) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h, JoinedLaw.w_zero, mul_zero] at hN; exact absurd hN (not_lt.2 hx)
    · exact h
  -- the blocks of `N` rounds
  set F' : Filtration ℕ mΩ := ⟨fun i => F (N * i), fun i j h => F.mono (Nat.mul_le_mul_left N h),
    fun i => F.le _⟩ with hF'
  set B : ℕ → Set Ω := fun i => {ω | ∀ j < N, ω ∈ E (N * i + j)} with hB
  have h1 : ∀ i A, MeasurableSet[F' i] A → MeasurableSet[F (N * i + N)] (A ∩ B i) ∧
      f (N * (i + 1)) ^ N * μ.real A ≤ μ.real (A ∩ B i) := fun i A hA =>
    run_chance F E hE f hf0 hf hchance (N * i) A hA N N le_rfl
  have hBm : ∀ i, MeasurableSet[F' (i + 1)] (B i) := fun i => by
    have h2 := (h1 i Set.univ MeasurableSet.univ).1
    rwa [Set.univ_inter] at h2
  have h2 := GrowingLevel.block_lemma (μ := μ) F' B hBm (fun i => f (N * (i + 1)) ^ N) (fun i => pow_nonneg (hf0 _) _)
    (JoinedLaw.not_summable_blocks (fun t => f t ^ N) (fun t => pow_nonneg (hf0 t) N)
      (fun s t h => pow_le_pow_left₀ (hf0 t) (hf h) N) N hN1 hsum)
    fun i => cond_ge_of_sets (F'.le i) (B i) (F'.le _ _ (hBm i)) _ fun A hA => (h1 i A hA).2
  filter_upwards [h2, hX0, hX] with ω h3 h4 h5
  refine frequently_atTop.2 fun a => ?_
  obtain ⟨i, hi, h6⟩ := frequently_atTop.1 h3 a
  refine ⟨N * i + N, le_trans hi (le_trans (Nat.le_mul_of_pos_left i hN1) (Nat.le_add_right _ _)), ?_⟩
  have h7 := JoinedLaw.run_level (x₀ := 0) (b := b) hϱ (X := fun t => X t ω) (s := N * i) N fun j hj => h5 _ (h6 j hj)
  have h8 : 0 ≤ (1 - ϱ) ^ N * X (N * i) ω := mul_nonneg (pow_nonneg (by linarith) N) (h4 _)
  simp only [mul_zero, sub_zero, zero_add] at h7
  linarith

/-! ### 9. A gate that fails, with recovery that weakens (after Proposition 11.24) -/

/-- (definition) A level whose recovery depends on it, known only up to the line `x'`: it starts at most at `x₀`, is
never negative, and as long as it is at most `x'` a round recovers at least `r(y)` at level `y`, and at most the level
itself, and adds at most `b` when the gate is down (`D`) and at most `u` when it is up. -/
structure Weakens (r : ℝ → ℝ) (x' x₀ u b : ℝ) (D : Set ℕ) (X : ℕ → ℝ) : Prop where
  start : X 0 ≤ x₀
  nonneg : ∀ t, 0 ≤ X t
  step : ∀ t, X t ≤ x' → ∃ s y, r (X t) ≤ s ∧ s ≤ X t ∧ X (t + 1) = X t - s + y ∧ (t ∈ D → y ≤ b) ∧ (t ∉ D → y ≤ u)

/-- (definition) The level until it first passes `x'`, and `0` from then on. -/
noncomputable def cut (x' : ℝ) (X : ℕ → ℝ) (t : ℕ) : ℝ := open Classical in if ∀ s < t, X s ≤ x' then X t else 0

/-- (helper) So cut, the level is a stock of Proposition 11.24 with the share `ϱ`, and it passes `x'` if the level
does. -/
theorem cut_stock {r : ℝ → ℝ} {ϱ x' x₀ b : ℝ} {D : Set ℕ} {X : ℕ → ℝ} (hϱ : ϱ ≤ 1)
    (hr : ∀ y ∈ Set.Icc 0 x', ϱ * y ≤ r y) (hϱx : 0 ≤ ϱ * x₀) (hb : 0 ≤ b) (hX : Weakens r x' x₀ (ϱ * x₀) b D X) :
    JoinedLaw.Stock ϱ x₀ b D (cut x' X) ∧ ∀ t, x' < X t → ∃ s, x' < cut x' X s := by
  classical
  constructor
  · refine ⟨by simpa [cut] using hX.start, fun t => ?_, fun t => ?_⟩
    · rw [cut]; split_ifs; exacts [hX.nonneg t, le_rfl]
    · by_cases h : ∀ s < t + 1, X s ≤ x'
      · have h1 : ∀ s < t, X s ≤ x' := fun s hs => h s (by omega)
        obtain ⟨s, y, h2, h3, h4, h5, h6⟩ := hX.step t (h t (by omega))
        have h7 := hr (X t) ⟨hX.nonneg t, h t (by omega)⟩
        rw [cut, cut, ite_eq_left h, ite_eq_left h1]
        rcases (hX.nonneg t).eq_or_lt with h8 | h8
        · refine ⟨1, y, hϱ, le_rfl, ?_, h5, h6⟩
          rw [h4, ← h8]
          have h10 : ϱ * X t = 0 := by rw [← h8, mul_zero]
          have h9 : s = 0 := le_antisymm (by rw [h8]; exact h3) (by linarith)
          rw [h9]; ring
        · refine ⟨s / X t, y, ?_, (div_le_one h8).2 h3, ?_, h5, h6⟩
          · rw [le_div_iff₀ h8]; linarith
          · rw [h4]; field_simp
      · refine ⟨1, 0, hϱ, le_rfl, ?_, fun _ => hb, fun _ => hϱx⟩
        rw [cut, ite_eq_right h]; ring
  · intro t ht
    have h1 : ∃ t, x' < X t := ⟨t, ht⟩
    refine ⟨Nat.find h1, ?_⟩
    rw [cut, ite_eq_left fun s hs => not_lt.1 (Nat.find_min h1 hs)]
    exact Nat.find_spec h1

/-- **Proposition 11.24(a) with a lower line (after Proposition 11.24).** Recovery weakens as the level rises, and
`r(y) ≥ ϱ y` is known only on `[0, x']`. If a round with the gate down adds at most `b ≤ ϱ x'`, and one with the gate
up at most `ϱ x₀`, the level never exceeds `x'`, in whatever rounds the gate is down. -/
theorem weakening_never {r : ℝ → ℝ} {ϱ x' x₀ b : ℝ} {D : Set ℕ} {X : ℕ → ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1)
    (hr : ∀ y ∈ Set.Icc 0 x', ϱ * y ≤ r y) (hx₀ : x₀ ≤ x') (hb0 : 0 ≤ b) (hb : b ≤ ϱ * x')
    (hX : Weakens r x' x₀ (ϱ * x₀) b D X) (t : ℕ) : X t ≤ x' := by
  have hx : 0 ≤ x₀ := (hX.nonneg 0).trans hX.start
  obtain ⟨h2, h3⟩ := cut_stock h1 hr (mul_nonneg h0 hx) hb0 hX
  by_contra h
  obtain ⟨s, h4⟩ := h3 t (not_le.1 h)
  exact absurd (JoinedLaw.passive_never h0 hx₀ hb h2 s) (not_le.2 h4)

/-- **Proposition 11.24(c) with a lower line (after Proposition 11.24).** With `r(y) ≥ ϱ y` known only on `[0, x']`,
and `N` and `G` taken for the line `x'`, the chance that the level ever exceeds `x'` is at most `∑ p t R t ^ (N − 1)`,
under the premises of (c) on the gate. -/
theorem weakening_bound [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (E : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F (t + 1)] (E t)) (G : ℕ∞) (p R : ℕ → ℝ)
    (hp : ∀ t, ∀ᵐ ω ∂μ, (μ⟦JoinedLaw.BeginsAt E G t|F t⟧) ω ≤ p t)
    (hR : ∀ t s, t ≤ s → ∀ᵐ ω ∂μ, ω ∈ E s → (μ⟦JoinedLaw.Again E G s|F (s + 1)⟧) ω ≤ R t)
    {r : ℝ → ℝ} {ϱ x₀ b x' : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (hr : ∀ y ∈ Set.Icc 0 x', ϱ * y ≤ r y)
    (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ} (hN : 1 ≤ N) (hG : JoinedLaw.ClearTime ϱ x₀ b x' N G) (X : ℕ → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, Weakens r x' x₀ (ϱ * x₀) b (JoinedLaw.downs E ω) fun t => X t ω) :
    μ {ω | ∃ t, x' < X t ω} ≤ ∑' t, ENNReal.ofReal (p t * R t ^ (N - 1)) := by
  have h2 : ∀ᵐ ω ∂μ, JoinedLaw.Stock ϱ x₀ b (JoinedLaw.downs E ω) (cut x' fun t => X t ω) ∧
      ∀ t, x' < X t ω → ∃ s, x' < cut x' (fun t => X t ω) s := by
    filter_upwards [hX] with ω h3
    have hx := mul_nonneg h0 ((h3.nonneg 0).trans h3.start)
    exact cut_stock h1 hr hx (by linarith) h3
  refine (measure_mono_ae ?_).trans (JoinedLaw.gate_bound F E hE G p R hp hR h0 hβ hN hG
    (fun t ω => cut x' (fun t => X t ω) t) (h2.mono fun ω h => h.1))
  filter_upwards [h2] with ω h3 ⟨t, h4⟩
  exact h3.2 t h4

/-- **The same with kinds of episode (Proposition 11.24(c), last sentence, with a lower line).** -/
theorem weakening_kinds [IsProbabilityMeasure μ] {ι : Type*} [Countable ι] (F : Filtration ℕ mΩ) (E : ℕ → Set Ω)
    (hE : ∀ t, MeasurableSet[F (t + 1)] (E t)) (kind : ℕ → Ω → ι)
    (hkind : ∀ t i, MeasurableSet[F (t + 1)] {ω | ω ∈ E t ∧ kind t ω = i}) (G : ℕ∞)
    (hstay : ∀ ω s j, ω ∈ E s → JoinedLaw.Near G s j → ω ∈ E j → (∀ k, s < k → k < j → ω ∉ E k) → kind j ω = kind s ω)
    (p R : ι → ℕ → ℝ)
    (hp : ∀ i t, ∀ᵐ ω ∂μ, (μ⟦{ω | ω ∈ JoinedLaw.BeginsAt E G t ∧ kind t ω = i}|F t⟧) ω ≤ p i t)
    (hR : ∀ i t s, t ≤ s → ∀ᵐ ω ∂μ, ω ∈ E s ∧ kind s ω = i → (μ⟦JoinedLaw.Again E G s|F (s + 1)⟧) ω ≤ R i t)
    {r : ℝ → ℝ} {ϱ x₀ b x' : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ 1) (hr : ∀ y ∈ Set.Icc 0 x', ϱ * y ≤ r y)
    (hβ : 0 ≤ b - ϱ * x₀) {N : ℕ} (hN : 1 ≤ N) (hG : JoinedLaw.ClearTime ϱ x₀ b x' N G) (X : ℕ → Ω → ℝ)
    (hX : ∀ᵐ ω ∂μ, Weakens r x' x₀ (ϱ * x₀) b (JoinedLaw.downs E ω) fun t => X t ω) :
    μ {ω | ∃ t, x' < X t ω} ≤ ∑' i, ∑' t, ENNReal.ofReal (p i t * R i t ^ (N - 1)) := by
  have h2 : ∀ᵐ ω ∂μ, JoinedLaw.Stock ϱ x₀ b (JoinedLaw.downs E ω) (cut x' fun t => X t ω) ∧
      ∀ t, x' < X t ω → ∃ s, x' < cut x' (fun t => X t ω) s := by
    filter_upwards [hX] with ω h3
    have hx := mul_nonneg h0 ((h3.nonneg 0).trans h3.start)
    exact cut_stock h1 hr hx (by linarith) h3
  refine (measure_mono_ae ?_).trans (JoinedLaw.kinds_bound F E hE kind hkind G hstay p R hp hR h0 hβ hN hG
    (fun t ω => cut x' (fun t => X t ω) t) (h2.mono fun ω h => h.1))
  filter_upwards [h2] with ω h3 ⟨t, h4⟩
  exact h3.2 t h4

/-- **The figures after Proposition 11.24.** With `r(y) = y (1 − y) / 5` the share up to the line `x'` is
`(1 − x') / 5`, which is `1/10` at `x' = 1/2`; and work of at most `1/25` a round keeps a level that starts at or
below `2/5` there. -/
theorem worked_weakening :
    (∀ x' : ℝ, ∀ y ∈ Set.Icc 0 x', (1 - x') / 5 * y ≤ y * (1 - y) / 5) ∧ ((1 : ℝ) - 1 / 2) / 5 = 1 / 10 ∧
      ∀ X s y : ℕ → ℝ, X 0 ≤ 2 / 5 → (∀ t, 0 ≤ X t) → (∀ t, X t * (1 - X t) / 5 ≤ s t ∧ s t ≤ X t) →
        (∀ t, y t ≤ 1 / 25) → (∀ t, X (t + 1) = X t - s t + y t) → ∀ t, X t ≤ 2 / 5 := by
  refine ⟨fun x' y hy => ?_, by norm_num, fun X s y h0 h1 h2 h3 h4 => ?_⟩
  · nlinarith [mul_nonneg hy.1 (sub_nonneg.2 hy.2)]
  · refine weakening_never (r := fun y => y * (1 - y) / 5) (ϱ := 1 / 10) (x₀ := 2 / 5) (b := 1 / 25) (D := ∅)
      (by norm_num) (by norm_num) (fun y hy => ?_) le_rfl (by norm_num) (by norm_num)
      ⟨h0, h1, fun t _ => ⟨s t, y t, (h2 t).1, (h2 t).2, h4 t, fun _ => h3 t, fun _ => (h3 t).trans (by norm_num)⟩⟩
    nlinarith [mul_nonneg hy.1 (sub_nonneg.2 hy.2)]

end Veil.StockRest
