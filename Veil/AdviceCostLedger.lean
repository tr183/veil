/-
veil: what the hardness of the advice costs, part 8: the ledger's guarantee whichever configuration is installed
(Proposition 10.33(a)). PROOFS, 24 December 2026.
The statements are those of statements/AdviceCostLedger_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.LedgerSpace

/-!
# Veil.AdviceCostLedger: a configuration short of the least keeps the ledger's guarantee

* `any_installed`, `any_installed_ever`: **Proposition 10.33(a).** In each round some configuration is installed, chosen
  from the history by any rule at all, the least or not. Each is charged its own certified bound, and every bound holds
  while the certificates hold. Then the conclusion of Theorem 5.1 holds, by round `T` and for all time.
* `no_share_on_debits`: on the debits actually made there is no share of the rounds that a configuration short of the
  least keeps, however small, even at a gap of `0`: the least plan may refuse work and debit little.

The premise of cover is asked of each configuration only where it is installed. The premise of spend, that a round is
opened only if the bound installed is within the allowance left, is the ledger's rule. A round that is refused is a
configuration of bound `0`.
-/

open MeasureTheory ProbabilityTheory Filter Finset Veil.LedgerSpace
open scoped ENNReal

namespace Veil.AdviceCost

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- (helper) The bound of the configuration installed is a quantity of the history. -/
theorem installed_measurable {m : MeasurableSpace Ω} {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {κ : Ω → ι} {b : ι → Ω → ℝ} (hκ : Measurable[m] κ) (hb : ∀ i, Measurable[m] (b i)) :
    Measurable[m] fun ω => b (κ ω) ω := by
  let _ := m
  have h1 : Measurable fun p : ι × Ω => b p.1 p.2 := measurable_from_prod_countable_right hb
  exact h1.comp (hκ.prodMk measurable_id)

/-- **Whichever configuration is installed, Theorem 5.1 holds (Proposition 10.33(a)), by round `T`.** `κ t`, a quantity of the
history, is the configuration installed in round `t`; `b i t ≥ 0` is the certified bound of the configuration `i` in that
round. Premises, for the rounds before `T` and only where the certificates hold: for each `i`, wherever it is the one
installed, the chance of a severe harm in the round, given the history, is at most its own bound; and the bound
installed is at most the allowance left. Nothing is asked of the rule that chooses. -/
theorem any_installed [IsProbabilityMeasure μ] {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω) (hS : ∀ t, MeasurableSet (S t)) (hG : ∀ t, MeasurableSet[F t] (G t))
    (hanti : Antitone G) (κ : ℕ → Ω → ι) (hκ : ∀ t, Measurable[F t] (κ t)) (b : ι → ℕ → Ω → ℝ)
    (hb : ∀ i t, Measurable[F t] (b i t)) (hb0 : ∀ i t ω, 0 ≤ b i t ω) (L₀ : ℝ) (T : ℕ)
    (hcover : ∀ i, ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → κ t ω = i → (μ⟦S (t + 1)|F t⟧) ω ≤ b i t ω)
    (hspend : ∀ t < T, ∀ᵐ ω ∂μ, ω ∈ G t → b (κ t ω) t ω ≤ allowance L₀ (fun t ω => b (κ t ω) t ω) t ω) :
    μ (⋃ t ∈ range T, S (t + 1)) ≤ μ (G T)ᶜ + ENNReal.ofReal L₀ := by
  exact ledger_space F S G hS hG hanti (fun t ω => b (κ t ω) t ω) (fun t => installed_measurable (hκ t) fun i => hb i t)
      (fun t ω => hb0 _ t ω) L₀ T (fun t ht => by
        filter_upwards [ae_all_iff.2 fun i => hcover i t ht] with ω h h1 using h _ h1 rfl) hspend

/-- **The same for all time.** -/
theorem any_installed_ever [IsProbabilityMeasure μ] {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (F : Filtration ℕ mΩ) (S G : ℕ → Set Ω) (hS : ∀ t, MeasurableSet (S t))
    (hG : ∀ t, MeasurableSet[F t] (G t)) (hanti : Antitone G) (κ : ℕ → Ω → ι) (hκ : ∀ t, Measurable[F t] (κ t))
    (b : ι → ℕ → Ω → ℝ) (hb : ∀ i t, Measurable[F t] (b i t)) (hb0 : ∀ i t ω, 0 ≤ b i t ω) (L₀ : ℝ)
    (hcover : ∀ i t, ∀ᵐ ω ∂μ, ω ∈ G t → κ t ω = i → (μ⟦S (t + 1)|F t⟧) ω ≤ b i t ω)
    (hspend : ∀ t, ∀ᵐ ω ∂μ, ω ∈ G t → b (κ t ω) t ω ≤ allowance L₀ (fun t ω => b (κ t ω) t ω) t ω) :
    μ (⋃ t, S (t + 1)) ≤ μ (⋃ t, (G t)ᶜ) + ENNReal.ofReal L₀ := by
  exact ledger_space_ever F S G hS hG hanti (fun t ω => b (κ t ω) t ω) (fun t => installed_measurable (hκ t) fun i => hb i t)
      (fun t ω => hb0 _ t ω) L₀ (fun t => by
        filter_upwards [ae_all_iff.2 fun i => hcover i t] with ω h h1 using h _ h1 rfl) hspend

/-- **On the debits actually made no share holds (Proposition 10.33(a)).** Whatever the share `s > 0`, the least bound
`Φs > 0`, the gap, and the allowance, there is a debit `d` within the least bound, that of a least plan that refuses most
work, such that the rounds that the other configuration lasts, each debited its whole bound, are fewer than the share
`s` of the rounds that the least lasts at the debit `d`. -/
theorem no_share_on_debits {s Φs gap L₀ : ℝ} (hs : 0 < s) (hΦ : 0 < Φs) (hgap : 0 ≤ gap) (hL : 0 < L₀) :
    ∃ d, 0 < d ∧ d ≤ Φs ∧ L₀ / ((1 + gap) * Φs) < s * (L₀ / d) := by
  refine ⟨min Φs (s * Φs / 2), lt_min hΦ (by positivity), min_le_left _ _, ?_⟩
  have hd : 0 < min Φs (s * Φs / 2) := lt_min hΦ (by positivity)
  have h1 : min Φs (s * Φs / 2) < s * ((1 + gap) * Φs) := by
    refine (min_le_right _ _).trans_lt ?_
    nlinarith [mul_pos hs hΦ, mul_nonneg hgap (mul_pos hs hΦ).le]
  rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) hd]
  nlinarith

end Veil.AdviceCost
