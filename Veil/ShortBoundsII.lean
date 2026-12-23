/-
veil: release 57, the short bounds of Section S9.13 that the catalog uses: numbers (2), (3), (5), (6) and (7). PROOFS,
23 December 2026.
The statements are those of statements/ShortBoundsII_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Judgment
import Veil.Levers
import Veil.RemovalDebit
import Veil.Stock
import Veil.Substitution
import Veil.WearOut

/-!
# Veil.ShortBoundsII: margins, floors, shares and lives

Statements of Section S9.13, "Short bounds that the catalog uses", by their numbers there. Rounds count from `0`.

- (2) The margin of a stock. `Gated`: the gate of Proposition 11.4(a), with exposure `z t` that it does not count,
  holds its upper stock at most at `x − y`. `margin_chance`, `margin_failed_rounds`, `counted_at_the_ceiling`;
  `excess_over_lives` and `excess_over_lives_lag`, with Proposition 12.21(3).
- (3) The floor of the common cap. `cap_floor`, for any deliberate charge of at most `c'` a unit;
  `cap_floor_any_number`, for `c · Top_m` with any `m`, and a charge for input within reach; `least_hazard_no_floor`;
  `worked_floors`.
- (5) Shares of one level. `shares_of_one_level`; `worked_share_logs`.
- (6) A party's share of a stock. `share_of_stock`, `share_always_served`.
- (7) Lives. `first_lives_charged_once`; `identities_from_capital` and `identities_with_income`, for the accounts of
  `Purse`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.ShortBoundsII

/-! ### (2) The margin of a stock -/

section Margin
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) The stock is at most the upper stock plus all that was added uncounted. -/
theorem uncounted_adds (X U r d e w : ℕ → ℝ) (ϱ ν : ℝ) (hX : ∀ t, X (t + 1) = (1 - r t) * X t + (d t + w t))
    (hU : ∀ t, U (t + 1) = (1 - ϱ) * U t + ν * e t) (hϱ : 0 ≤ ϱ) (hr : ∀ t, ϱ ≤ r t ∧ r t ≤ 1)
    (hd : ∀ t, 0 ≤ d t ∧ d t ≤ ν * e t) (hw : ∀ t, 0 ≤ w t) (hX0 : 0 ≤ X 0) (hU0 : X 0 ≤ U 0) :
    ∀ t, 0 ≤ X t ∧ X t ≤ U t + ∑ s ∈ range t, w s := by
  intro t
  induction t with
  | zero => simpa using ⟨hX0, hU0⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := hr t
    have h4 : (1 - r t) * X t ≤ (1 - ϱ) * X t := mul_le_mul_of_nonneg_right (by linarith) h1
    have h5 : (1 - ϱ) * X t ≤ (1 - ϱ) * (U t + ∑ s ∈ range t, w s) := mul_le_mul_of_nonneg_left h2 (by linarith)
    have h6 : 0 ≤ ϱ * ∑ s ∈ range t, w s := mul_nonneg hϱ (sum_nonneg fun s _ => hw s)
    have h7 : 0 ≤ (1 - r t) * X t := mul_nonneg (by linarith) h1
    rw [hX, hU, sum_range_succ]
    exact ⟨by linarith [(hd t).1, hw t], by nlinarith [(hd t).2]⟩

/-- (definition) The setting of (2) in Section S9.13. `X` is the stock, `U` the gate's upper stock, `r` the recovery,
`ν` the potency, at most `νb`, `e` the exposure that the gate counts, and `z` what runs and the gate does not count.
The gate holds `U` at most at `x − y`. -/
structure Gated (X U r ν e z : ℕ → Ω → ℝ) (ϱ νb x y : ℝ) : Prop where
  stock : ∀ t ω, X (t + 1) ω = (1 - r t ω) * X t ω + ν t ω * (e t ω + z t ω)
  upper : ∀ t ω, U (t + 1) ω = (1 - ϱ) * U t ω + νb * e t ω
  recovers : ∀ t ω, ϱ ≤ r t ω ∧ r t ω ≤ 1
  potency : ∀ t ω, 0 ≤ ν t ω ∧ ν t ω ≤ νb
  counted : ∀ t ω, 0 ≤ e t ω
  uncounted : ∀ t ω, 0 ≤ z t ω
  start : ∀ ω, 0 ≤ X 0 ω ∧ X 0 ω ≤ U 0 ω
  held : ∀ t ω, U t ω ≤ x - y

/-- **The margin of a stock (Section S9.13(2)).** If the gate holds its upper stock at most at `x − y`, with `y > 0`,
the stock ever passes `x` with chance at most `νb E[∑ z t] / y`, whatever the gate does not count. -/
theorem margin_chance {X U r ν e z : ℕ → Ω → ℝ} {ϱ νb x y : ℝ} (h : Gated X U r ν e z ϱ νb x y) (hϱ : 0 ≤ ϱ)
    (hy : 0 < y) (hz : ∀ t, Measurable (z t)) :
    μ {ω | ∃ t, x < X t ω} ≤ ENNReal.ofReal νb * (∫⁻ ω, ∑' t, ENNReal.ofReal (z t ω) ∂μ) / ENNReal.ofReal y := by
  have hm : ∀ t, Measurable fun ω => ENNReal.ofReal (z t ω) := fun t => (hz t).ennreal_ofReal
  have hS : AEMeasurable (fun ω => ∑' t, ENNReal.ofReal (z t ω)) μ := AEMeasurable.tsum fun t => (hm t).aemeasurable
  have h1 : {ω | ∃ t, x < X t ω} ⊆ {ω | ENNReal.ofReal y ≤ ENNReal.ofReal νb * ∑' t, ENNReal.ofReal (z t ω)} := by
    rintro ω ⟨t, ht⟩
    have hν : 0 ≤ νb := (h.potency 0 ω).1.trans (h.potency 0 ω).2
    have h2 := (uncounted_adds (fun t => X t ω) (fun t => U t ω) (fun t => r t ω) (fun t => ν t ω * e t ω)
      (fun t => e t ω) (fun t => ν t ω * z t ω) ϱ νb (fun t => by rw [h.stock]; ring) (fun t => h.upper t ω) hϱ
      (fun t => h.recovers t ω) (fun t => ⟨mul_nonneg (h.potency t ω).1 (h.counted t ω),
        mul_le_mul_of_nonneg_right (h.potency t ω).2 (h.counted t ω)⟩)
      (fun t => mul_nonneg (h.potency t ω).1 (h.uncounted t ω)) (h.start ω).1 (h.start ω).2 t).2
    have h3 : ∑ s ∈ range t, ν s ω * z s ω ≤ νb * ∑ s ∈ range t, z s ω := by
      rw [mul_sum]; exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (h.potency s ω).2 (h.uncounted s ω)
    have h4 : y ≤ νb * ∑ s ∈ range t, z s ω := by linarith [h.held t ω]
    calc ENNReal.ofReal y ≤ ENNReal.ofReal (νb * ∑ s ∈ range t, z s ω) := ENNReal.ofReal_le_ofReal h4
      _ = ENNReal.ofReal νb * ∑ s ∈ range t, ENNReal.ofReal (z s ω) := by
          rw [ENNReal.ofReal_mul hν, ENNReal.ofReal_sum_of_nonneg fun s _ => h.uncounted s ω]
      _ ≤ _ := mul_le_mul' le_rfl (sum_le_tsum _)
  calc μ {ω | ∃ t, x < X t ω} ≤ μ {ω | ENNReal.ofReal y ≤ ENNReal.ofReal νb * ∑' t, ENNReal.ofReal (z t ω)} :=
        measure_mono h1
    _ ≤ (∫⁻ ω, ENNReal.ofReal νb * ∑' t, ENNReal.ofReal (z t ω) ∂μ) / ENNReal.ofReal y :=
        meas_ge_le_lintegral_div (hS.const_mul _) (ENNReal.ofReal_pos.2 hy).ne' ENNReal.ofReal_ne_top
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- **The margin of a stock, by failed rounds (Section S9.13(2)).** Round `t` fails, `bad t`, with chance at most
`f t` (a bound given every past gives this), and only a round that fails adds to the stock what the gate does not
count, `w t`, at most `b > 0`. Then the stock ever passes `x` with chance at most `∑ f t / (⌊y / b⌋ + 1)`. No
independence is asked. -/
theorem margin_failed_rounds (X U r d e w : ℕ → Ω → ℝ) (ϱ νb x y b : ℝ) (hϱ : 0 ≤ ϱ) (hy : 0 < y) (hb : 0 < b)
    (hX : ∀ t ω, X (t + 1) ω = (1 - r t ω) * X t ω + (d t ω + w t ω))
    (hU : ∀ t ω, U (t + 1) ω = (1 - ϱ) * U t ω + νb * e t ω) (hr : ∀ t ω, ϱ ≤ r t ω ∧ r t ω ≤ 1)
    (hd : ∀ t ω, 0 ≤ d t ω ∧ d t ω ≤ νb * e t ω) (hw : ∀ t ω, 0 ≤ w t ω) (hstart : ∀ ω, 0 ≤ X 0 ω ∧ X 0 ω ≤ U 0 ω)
    (hheld : ∀ t ω, U t ω ≤ x - y) (bad : ℕ → Set Ω) (hbad : ∀ t, MeasurableSet (bad t))
    (honly : ∀ t ω, w t ω ≤ (bad t).indicator (fun _ => b) ω) (f : ℕ → ℝ≥0∞) (hf : ∀ t, μ (bad t) ≤ f t) :
    μ {ω | ∃ t, x < X t ω} ≤ (∑' t, f t) / (⌊y / b⌋₊ + 1 : ℕ) := by
  have hm : ∀ t, Measurable ((bad t).indicator fun _ => (1 : ℝ≥0∞)) := fun t => measurable_const.indicator (hbad t)
  have h1 : {ω | ∃ t, x < X t ω} ⊆ {ω | ((⌊y / b⌋₊ + 1 : ℕ) : ℝ≥0∞) ≤ ∑' t, (bad t).indicator (fun _ => 1) ω} := by
    classical
    rintro ω ⟨t, ht⟩
    have h2 := (uncounted_adds (fun t => X t ω) (fun t => U t ω) (fun t => r t ω) (fun t => d t ω)
      (fun t => e t ω) (fun t => w t ω) ϱ νb (fun t => hX t ω) (fun t => hU t ω) hϱ (fun t => hr t ω)
      (fun t => hd t ω) (fun t => hw t ω) (hstart ω).1 (hstart ω).2 t).2
    have h3 : ∑ s ∈ range t, w s ω ≤ #{s ∈ range t | ω ∈ bad s} * b := by
      refine (sum_le_sum fun s _ => honly s ω).trans_eq ?_
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      exact sum_congr rfl fun s _ => by by_cases h : ω ∈ bad s <;> simp [h]
    have h4 : y / b < #{s ∈ range t | ω ∈ bad s} := by
      rw [div_lt_iff₀ hb]; linarith [hheld t ω]
    have h5 : ⌊y / b⌋₊ + 1 ≤ #{s ∈ range t | ω ∈ bad s} := Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 h4)
    calc ((⌊y / b⌋₊ + 1 : ℕ) : ℝ≥0∞) ≤ (#{s ∈ range t | ω ∈ bad s} : ℝ≥0∞) := by exact_mod_cast h5
      _ = ∑ s ∈ range t, (bad s).indicator (fun _ => 1) ω := by
          rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
          exact sum_congr rfl fun s _ => by by_cases h : ω ∈ bad s <;> simp [h]
      _ ≤ _ := sum_le_tsum _
  calc μ {ω | ∃ t, x < X t ω} ≤ _ := measure_mono h1
    _ ≤ (∫⁻ ω, ∑' t, (bad t).indicator (fun _ => 1) ω ∂μ) / (⌊y / b⌋₊ + 1 : ℕ) :=
        meas_ge_le_lintegral_div (AEMeasurable.tsum fun t => (hm t).aemeasurable) (by simp) (ENNReal.natCast_ne_top _)
    _ ≤ _ := by
        rw [lintegral_tsum fun t => (hm t).aemeasurable]
        refine ENNReal.div_le_div_right (tsum_le_tsum fun t => ?_) _
        rw [lintegral_indicator_const (hbad t), one_mul]; exact hf t

/-- **The margin of a stock, counted at the ceiling (Section S9.13(2)).** If on every path `z t ≤ (g − 1) e t`, a gate
that counts `g νb` a unit keeps the stock at most `x` on every path. `Stock.gateAdm` is what the gate of Proposition
11.4 admits. -/
theorem counted_at_the_ceiling (X r ν z req : ℕ → ℝ) (ϱ νb x U₀ g : ℝ)
    (hX : ∀ t, X (t + 1) = (1 - r t) * X t + ν t * (Stock.gateAdm ϱ (g * νb) x U₀ req t + z t)) (hϱ : 0 ≤ ϱ)
    (hr : ∀ t, ϱ ≤ r t ∧ r t ≤ 1) (hν : ∀ t, 0 ≤ ν t ∧ ν t ≤ νb) (hreq : ∀ t, 0 ≤ req t) (hg : 1 ≤ g)
    (hz : ∀ t, 0 ≤ z t ∧ z t ≤ (g - 1) * Stock.gateAdm ϱ (g * νb) x U₀ req t) (hX0 : 0 ≤ X 0) (hU0 : X 0 ≤ U₀)
    (hx : U₀ ≤ x) : ∀ t, 0 ≤ X t ∧ X t ≤ x := by
  have hνb : 0 ≤ νb := (hν 0).1.trans (hν 0).2
  have h1 := Stock.gateU_bounds ϱ (g * νb) x U₀ req hϱ ((hr 0).1.trans (hr 0).2) (by positivity) hreq
    (hX0.trans hU0) hx
  have h2 : ∀ t, 0 ≤ Stock.gateAdm ϱ (g * νb) x U₀ req t := fun t => by
    unfold Stock.gateAdm; split_ifs; exacts [hreq _, le_rfl]
  have h3 := uncounted_adds X (Stock.gateU ϱ (g * νb) x U₀ req) r
    (fun t => ν t * (Stock.gateAdm ϱ (g * νb) x U₀ req t + z t)) (Stock.gateAdm ϱ (g * νb) x U₀ req) (fun _ => 0) ϱ
    (g * νb) (fun t => by rw [hX, add_zero]) (Stock.gateU_succ _ _ _ _ _) hϱ hr (fun t => ?_) (fun _ => le_rfl) hX0 hU0
  · intro t
    have h4 := h3 t
    rw [sum_const_zero, add_zero] at h4
    exact ⟨h4.1, h4.2.trans (h1 t).2⟩
  · have h5 := add_nonneg (h2 t) (hz t).1
    refine ⟨mul_nonneg (hν t).1 h5, (mul_le_mul_of_nonneg_right (hν t).2 h5).trans ?_⟩
    have h6 := mul_le_mul_of_nonneg_left (hz t).2 hνb
    linarith

/-- **The excess of audited operators (Section S9.13(2), with Proposition 12.21(3)).** Over `M` lives, let the exposure
`z j n` that life `j` runs uncounted in round `n` be at most `c`, in the text `(g − 1) E`, and let each round with an
excess be found with chance at least `rate` given every past. In each life at most `ℓ` of it runs after the first
finding. Then all of it is on average at most `M (c / rate + ℓ)`. If a finding ends the life at once, `ℓ = 0`
(`excess_over_lives`); if the life can go on for `d` more rounds, `ℓ = d c`. -/
theorem excess_over_lives_lag [IsProbabilityMeasure μ] (M : ℕ) (F : Fin M → Filtration ℕ mΩ)
    (up excess found : Fin M → ℕ → Set Ω) (z : Fin M → ℕ → Ω → ℝ≥0∞) (hup : ∀ j n, MeasurableSet[F j n] (up j n))
    (hexc : ∀ j n, MeasurableSet[F j n] (excess j n)) (hfound : ∀ j n, MeasurableSet[F j (n + 1)] (found j n))
    (hzm : ∀ j n, Measurable (z j n)) (rate : ℝ) (hrate : 0 < rate) (c ℓ : ℝ≥0∞) (hz : ∀ j n ω, z j n ω ≤ c)
    (honly : ∀ j n ω, ω ∉ up j n ∩ excess j n → z j n ω = 0)
    (hcheck : ∀ j n, ∀ᵐ ω ∂μ, ω ∈ up j n ∩ excess j n → rate ≤ (μ⟦found j n|F j n⟧) ω)
    (hlag : ∀ j ω, ∑' n, (up j n ∩ excess j n ∩ (Substitution.clear (up j) (excess j) (found j) n)ᶜ).indicator
      (z j n) ω ≤ ℓ) :
    ∫⁻ ω, ∑ j, ∑' n, z j n ω ∂μ ≤ M * (c / ENNReal.ofReal rate + ℓ) := by
  have h1 : ∀ j ω, ∑' n, z j n ω = ∑' n, (up j n ∩ excess j n).indicator (z j n) ω := fun j ω =>
    tsum_congr fun n => by
      by_cases h : ω ∈ up j n ∩ excess j n
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, honly j n ω h]
  rw [lintegral_finsetSum' _ fun j _ => AEMeasurable.tsum fun n => (hzm j n).aemeasurable]
  calc ∑ j, ∫⁻ ω, ∑' n, z j n ω ∂μ ≤ ∑ _j : Fin M, (c / ENNReal.ofReal rate + ℓ) := by
        refine sum_le_sum fun j _ => ?_
        rw [lintegral_congr (h1 j)]
        exact Substitution.life_exposure_lag (F j) (up j) (excess j) (found j) (z j) (hup j) (hexc j) (hfound j) hrate
          (hz j) (fun n => (hcheck j n).mono fun ω h h2 => h h2.1) (hlag j)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The excess of audited operators, where a finding ends the life at once (Section S9.13(2)).** Then all of it is on
average at most `M c / rate`, in the text `M (g − 1) E / r`. -/
theorem excess_over_lives [IsProbabilityMeasure μ] (M : ℕ) (F : Fin M → Filtration ℕ mΩ)
    (up excess found : Fin M → ℕ → Set Ω) (z : Fin M → ℕ → Ω → ℝ≥0∞) (hup : ∀ j n, MeasurableSet[F j n] (up j n))
    (hexc : ∀ j n, MeasurableSet[F j n] (excess j n)) (hfound : ∀ j n, MeasurableSet[F j (n + 1)] (found j n))
    (hzm : ∀ j n, Measurable (z j n)) (rate : ℝ) (hrate : 0 < rate) (c : ℝ≥0∞) (hz : ∀ j n ω, z j n ω ≤ c)
    (honly : ∀ j n ω, ω ∉ up j n ∩ excess j n → z j n ω = 0)
    (hcheck : ∀ j n, ∀ᵐ ω ∂μ, ω ∈ up j n ∩ excess j n → rate ≤ (μ⟦found j n|F j n⟧) ω)
    (hend : ∀ j n k, n < k → ∀ ω, ω ∈ up j n → ω ∈ excess j n → ω ∈ found j n → ω ∉ up j k) :
    ∫⁻ ω, ∑ j, ∑' n, z j n ω ∂μ ≤ M * c / ENNReal.ofReal rate := by
  have h1 := excess_over_lives_lag M F up excess found z hup hexc hfound hzm rate hrate c 0 hz honly hcheck fun j =>
    Substitution.lag_zero (up j) (excess j) (found j) (z j) (hend j)
  rwa [add_zero, ← mul_div_assoc] at h1

end Margin

/-! ### (3) The floor of the common cap -/

section Floor

/-- **The floor of the common cap (Section S9.13(3)).** Let every record `u p` be at most `u₀`, let the round have the
positions `ι`, the places kept for newcomers included, and let the deliberate charge `K` be at most `c'` a unit of all
exposure. The largest common level `θ` that fits the allotment `a` gives every position at least the lesser of its
demand and `a / (n (c' + u₀))`. -/
theorem cap_floor {ι : Type*} [Fintype ι] [Nonempty ι] (K : (ι → ℝ) → ℝ) (u D : ι → ℝ) (c' u₀ a M θ : ℝ)
    (hK : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p) → K e ≤ c' * ∑ p, e p) (hu : ∀ p, u p ≤ u₀) (hpos : 0 < c' + u₀)
    (ha : 0 ≤ a) (hD : ∀ p, 0 ≤ D p ∧ D p ≤ M)
    (hθ : IsGreatest {θ : ℝ | 0 ≤ θ ∧ θ ≤ M ∧
      K (fun p => min (D p) θ) + ∑ p, u p * min (D p) θ ≤ a} θ) (p : ι) :
    min (D p) (a / (Fintype.card ι * (c' + u₀))) ≤ min (D p) θ := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hM : 0 ≤ M := (hD p).1.trans (hD p).2
  have h0 : 0 ≤ a / (Fintype.card ι * (c' + u₀)) := by positivity
  have h1 : min (a / (Fintype.card ι * (c' + u₀))) M ≤ θ := by
    refine hθ.2 ⟨le_min h0 hM, min_le_right _ _, ?_⟩
    set l := min (a / (Fintype.card ι * (c' + u₀))) M with hl
    have hl0 : 0 ≤ l := le_min h0 hM
    have h2 : ∀ q, 0 ≤ min (D q) l := fun q => le_min (hD q).1 hl0
    have h3 : ∑ q, u q * min (D q) l ≤ u₀ * ∑ q, min (D q) l := by
      rw [mul_sum]; exact sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hu q) (h2 q)
    have h4 : ∑ q, min (D q) l ≤ Fintype.card ι * l := by
      refine (sum_le_sum fun q _ => min_le_right (D q) l).trans_eq ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
    have h5 : l ≤ a / (Fintype.card ι * (c' + u₀)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h5
    calc _ ≤ (c' + u₀) * ∑ q, min (D q) l := by linarith [hK _ h2]
      _ ≤ (c' + u₀) * (Fintype.card ι * l) := mul_le_mul_of_nonneg_left h4 hpos.le
      _ ≤ a := by linarith
  rcases le_total (a / (Fintype.card ι * (c' + u₀))) M with h2 | h2
  · rw [min_eq_left h2] at h1; exact min_le_min le_rfl h1
  · rw [min_eq_right h2] at h1
    rw [min_eq_left ((hD p).2.trans h2), min_eq_left ((hD p).2.trans h1)]

/-- **The floor, however many parties are the adversary's (Section S9.13(3)).** With the deliberate charge `c Top_m`,
for any `m`, and `cI` a unit for all input within reach, `c' = c + cI`. With `cI = 0` this is `c' = c`, and with the
potency for `c` it is the case in which the checks get no credit. -/
theorem cap_floor_any_number {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (m : ℕ) (u D : ι → ℝ)
    (c cI u₀ a M θ : ℝ) (hc : 0 ≤ c) (hu : ∀ p, u p ≤ u₀) (hpos : 0 < c + cI + u₀) (ha : 0 ≤ a)
    (hD : ∀ p, 0 ≤ D p ∧ D p ≤ M)
    (hθ : IsGreatest {θ : ℝ | 0 ≤ θ ∧ θ ≤ M ∧
      c * topSum m (fun p => min (D p) θ) + cI * ∑ p, min (D p) θ + ∑ p, u p * min (D p) θ ≤ a} θ) (p : ι) :
    min (D p) (a / (Fintype.card ι * (c + cI + u₀))) ≤ min (D p) θ := by
  refine cap_floor (fun e => c * topSum m e + cI * ∑ p, e p) u D (c + cI) u₀ a M θ (fun e he => ?_) hu hpos ha hD hθ p
  have h1 := mul_le_mul_of_nonneg_left (Levers.more_topSum_le_sum e he m) hc
  linarith

/-- **Without an allotment there is no floor (Section S9.13(3), last sentence).** Where refusing costs nothing, the
plan that serves no one has the least hazard, strictly, whatever the demands. -/
theorem least_hazard_no_floor {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c : ℝ) (u : ι → ℝ) (hc : 0 ≤ c)
    (hu : ∀ p, 0 < u p) (e : ι → ℝ) (he : ∀ p, 0 ≤ e p) (hne : e ≠ 0) : hazard m c u 0 < hazard m c u e := by
  have h1 : 0 ≤ topSum m e := Judgment.top_nonneg m e he
  obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
  have h2 : 0 < ∑ q, u q * e q := sum_pos' (fun q _ => mul_nonneg (hu q).le (he q))
    ⟨p, mem_univ p, mul_pos (hu p) (lt_of_le_of_ne (he p) (Ne.symm hp))⟩
  have h3 : hazard m c u 0 = 0 := by
    have h4 : topSum m (0 : ι → ℝ) ≤ 0 := by
      have := Levers.more_topSum_le_sum (0 : ι → ℝ) (fun _ => le_rfl) m
      simpa using this
    have h5 : topSum m (0 : ι → ℝ) = 0 := le_antisymm h4 (Judgment.top_nonneg m _ fun _ => le_rfl)
    simp [hazard, h5]
  rw [h3, hazard]
  have := mul_nonneg hc h1
  linarith

/-- **The numbers of (3) (Section S9.13), in Section 10's round.** The cap `a / (6c + U)` is `0.290`; with one more
record at `u₀` it is `0.281`; with every record there `0.075`; with every party the adversary's `0.026`; with no
credit for the checks `0.015`; with all input within reach `0.025` at `cI = c`, `0.020` with every record at `u₀` too,
and `0.0009` at `cI = γ`. Each is stated as the interval that rounds to it. -/
theorem worked_floors (i c g a U : ℝ) (hi : i = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (hg : g = 1 / 1000)
    (hc : c = g * i) (ha : a = 9 / 10 ^ 5) (hU : U = 90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) :
    (0.2895 < a / (6 * c + U) ∧ a / (6 * c + U) < 0.2905) ∧
      (0.2805 < a / (6 * c + (U - 1 / 10 ^ 7 + 1 / 10 ^ 5)) ∧ a / (6 * c + (U - 1 / 10 ^ 7 + 1 / 10 ^ 5)) < 0.2815) ∧
      (0.0745 < a / (6 * c + 100 * (1 / 10 ^ 5)) ∧ a / (6 * c + 100 * (1 / 10 ^ 5)) < 0.0755) ∧
      (0.0255 < a / (100 * c + U) ∧ a / (100 * c + U) < 0.0265) ∧
      (0.0145 < a / (6 * g + U) ∧ a / (6 * g + U) < 0.0155) ∧
      (0.0245 < a / (6 * c + 100 * c + U) ∧ a / (6 * c + 100 * c + U) < 0.0255) ∧
      (0.0195 < a / (6 * c + 100 * c + 100 * (1 / 10 ^ 5)) ∧
        a / (6 * c + 100 * c + 100 * (1 / 10 ^ 5)) < 0.0205) ∧
      (0.00085 < a / (6 * c + 100 * g + U) ∧ a / (6 * c + 100 * g + U) < 0.00095) := by
  subst hi hc hg ha hU
  norm_num
end Floor

/-! ### (5) Shares of one level -/

section OneLevel
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) The chance of a known event and a failure, by the bound on the failure given what is known. -/
theorem fails_and_known {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (B E : Set Ω) (hB : MeasurableSet[m] B) (hE : MeasurableSet E) (v : Ω → ℝ≥0∞)
    (h : ∀ᵐ ω ∂μ, ω ∈ B → ENNReal.ofReal ((μ⟦E|m⟧) ω) ≤ v ω) : μ (B ∩ E) ≤ ∫⁻ ω in B, v ω ∂μ := by
  have hi : Integrable (E.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hE
  have h0 : ∀ᵐ ω ∂μ, 0 ≤ (μ⟦E|m⟧) ω := condExp_nonneg (Eventually.of_forall fun ω =>
    Set.indicator_nonneg (fun _ _ => zero_le_one) ω)
  have h1 : ∫ ω in B, (μ⟦E|m⟧) ω ∂μ = μ.real (B ∩ E) := by
    rw [setIntegral_condExp hm hi hB, setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  calc μ (B ∩ E) = ENNReal.ofReal (μ.real (B ∩ E)) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ = ENNReal.ofReal (∫ ω in B, (μ⟦E|m⟧) ω ∂μ) := by rw [h1]
    _ = ∫⁻ ω in B, ENNReal.ofReal ((μ⟦E|m⟧) ω) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn (ae_restrict_of_ae h0)
    _ ≤ ∫⁻ ω in B, v ω ∂μ := lintegral_mono_ae ((ae_restrict_iff' (hm _ hB)).2 h)

/-- **Shares of one level (Section S9.13(5)).** Round `t` takes `R t` new certificates, a number known before the
round's evidence; it may depend on the past. Given the past each is wrong with chance at most
`δ / (2 (t + 1) (t + 2) R t)`, in the text `δ / (2 t (t + 1) R)` with rounds from `1`. Then all of them hold together
but for chance `δ / 2`, however many claim. -/
theorem shares_of_one_level [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (R : ℕ → Ω → ℕ)
    (hR : ∀ t, Measurable[F t] (R t)) (wrong : ℕ → ℕ → Set Ω) (hw : ∀ t i, MeasurableSet (wrong t i)) (δ : ℝ)
    (hδ : 0 ≤ δ)
    (hlevel : ∀ t i, ∀ᵐ ω ∂μ, i < R t ω → (μ⟦wrong t i|F t⟧) ω ≤ δ / (2 * ((t + 1) * (t + 2)) * R t ω)) :
    μ {ω | ∃ t i, i < R t ω ∧ ω ∈ wrong t i} ≤ ENNReal.ofReal (δ / 2) := by
  have h1 : ∀ t i, MeasurableSet[F t] {ω | i < R t ω} := fun t i =>
    measurableSet_lt (@measurable_const _ _ _ (F t) i) (hR t)
  have hRm : ∀ t, Measurable (R t) := fun t => (hR t).mono (F.le t) le_rfl
  have hvm : ∀ t, Measurable fun ω => ENNReal.ofReal (δ / (2 * ((t + 1) * (t + 2)) * R t ω)) := fun t =>
    (measurable_from_nat (f := fun n : ℕ => ENNReal.ofReal (δ / (2 * ((t + 1) * (t + 2)) * n)))).comp (hRm t)
  have h2 : ∀ t, ∑' i, μ ({ω | i < R t ω} ∩ wrong t i) ≤ ENNReal.ofReal (δ / 2 / ((t + 1) * (t + 2))) := by
    intro t
    calc ∑' i, μ ({ω | i < R t ω} ∩ wrong t i) ≤
          ∑' i, ∫⁻ ω, {ω | i < R t ω}.indicator
            (fun ω => ENNReal.ofReal (δ / (2 * ((t + 1) * (t + 2)) * R t ω))) ω ∂μ := by
          refine tsum_le_tsum fun i => ?_
          rw [lintegral_indicator (F.le t _ (h1 t i))]
          exact fails_and_known (F.le t) _ _ (h1 t i) (hw t i) _
            ((hlevel t i).mono fun ω h h3 => ENNReal.ofReal_le_ofReal (h h3))
      _ = ∫⁻ ω, ∑' i, {ω | i < R t ω}.indicator
            (fun ω => ENNReal.ofReal (δ / (2 * ((t + 1) * (t + 2)) * R t ω))) ω ∂μ :=
          (lintegral_tsum fun i => ((hvm t).indicator (F.le t _ (h1 t i))).aemeasurable).symm
      _ ≤ ∫⁻ _ω, ENNReal.ofReal (δ / 2 / ((t + 1) * (t + 2))) ∂μ := by
          refine lintegral_mono fun ω => ?_
          have h3 : ∀ i, {ω | i < R t ω}.indicator (fun ω => ENNReal.ofReal (δ / (2 * ((t + 1) * (t + 2)) * R t ω))) ω =
              if i ∈ range (R t ω) then ENNReal.ofReal (δ / (2 * ((t + 1) * (t + 2)) * R t ω)) else 0 := fun i => by
            simp [Set.indicator_apply]
          dsimp only
          rw [tsum_congr h3, tsum_eq_sum (s := range (R t ω)) fun i hi => ite_eq_right hi,
            sum_congr rfl fun i hi => ite_eq_left hi, sum_const, card_range, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos (R t ω) with h4 | h4
          · rw [h4]; simp
          · have h5 : (0 : ℝ) < R t ω := by exact_mod_cast h4
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h5.le]
            refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
            field_simp
      _ = _ := by simp
  have h6 : {ω | ∃ t i, i < R t ω ∧ ω ∈ wrong t i} = ⋃ t, ⋃ i, {ω | i < R t ω} ∩ wrong t i := by
    ext ω; simp
  rw [h6]
  calc _ ≤ ∑' t, ∑' i, μ ({ω | i < R t ω} ∩ wrong t i) :=
        (measure_iUnion_le _).trans (tsum_le_tsum fun t => measure_iUnion_le _)
    _ ≤ ∑' t : ℕ, ENNReal.ofReal (δ / 2 / ((t + 1) * (t + 2))) := tsum_le_tsum h2
    _ = _ := WearOut.split_allowance (δ / 2) (by positivity)

/-- **The logarithms of (5) (Section S9.13).** `ln (2 · 100 · 101 · 10)` is `12.2` and `ln (2 · 10 ^ 6 (10 ^ 6 + 1))`
is `28.3`, to one decimal. -/
theorem worked_share_logs : 12.2 < Real.log (2 * 100 * 101 * 10) ∧ Real.log (2 * 100 * 101 * 10) < 12.25 ∧
    28.3 < Real.log (2 * 10 ^ 6 * (10 ^ 6 + 1)) ∧ Real.log (2 * 10 ^ 6 * (10 ^ 6 + 1)) < 28.35 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have lo : ∀ (x : ℝ) (a b : ℕ), 0 < x → (2 : ℝ) ^ a < x ^ b → a * Real.log 2 < b * Real.log x := fun x a b hx h => by
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at this
  have hi : ∀ (x : ℝ) (a b : ℕ), 0 < x → x ^ b < (2 : ℝ) ^ a → b * Real.log x < a * Real.log 2 := fun x a b hx h => by
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at this
  have h3 := lo (2 * 100 * 101 * 10) 229 13 (by norm_num) (by norm_num)
  have h4 := hi (2 * 100 * 101 * 10) 141 8 (by norm_num) (by norm_num)
  have h5 := lo (2 * 10 ^ 6 * (10 ^ 6 + 1)) 245 6 (by norm_num) (by norm_num)
  have h6 := hi (2 * 10 ^ 6 * (10 ^ 6 + 1)) 409 10 (by norm_num) (by
    rw [show (2 : ℝ) ^ 409 = 2 ^ 200 * 2 ^ 200 * 2 ^ 9 by rw [← pow_add, ← pow_add]]; norm_num)
  push_cast at h3 h4 h5 h6
  norm_num at h3 h4 h5 h6 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
end OneLevel

/-! ### (6) A party's share of a stock -/

section Shares

/-- **A party's share of a stock (Section S9.13(6)).** Each party `p` has a gate of its own, at the threshold `s p x`,
on its part of the upper stock, and the shares sum to at most `1`. The parts at the start sum to at least the stock
then, and each is at most `s p x`: without that the claim fails (`ShortBoundsIIControls.start_above_its_share`). Then
the stock is at most the sum of the parts, and at most `x`, in every round. -/
theorem share_of_stock {ι : Type*} [Fintype ι] (X r : ℕ → ℝ) (ν req : ι → ℕ → ℝ) (c₀ s : ι → ℝ) (ϱ νb x : ℝ)
    (hX : ∀ t, X (t + 1) = (1 - r t) * X t + ∑ p, ν p t * Stock.gateAdm ϱ νb (s p * x) (c₀ p) (req p) t)
    (hϱ : 0 ≤ ϱ) (hr : ∀ t, ϱ ≤ r t ∧ r t ≤ 1) (hνb : 0 ≤ νb) (hν : ∀ p t, 0 ≤ ν p t ∧ ν p t ≤ νb)
    (hreq : ∀ p t, 0 ≤ req p t) (hx : 0 ≤ x) (hs : ∑ p, s p ≤ 1) (hc₀ : ∀ p, 0 ≤ c₀ p ∧ c₀ p ≤ s p * x)
    (hX0 : 0 ≤ X 0) (hstart : X 0 ≤ ∑ p, c₀ p) :
    ∀ t, 0 ≤ X t ∧ X t ≤ ∑ p, Stock.gateU ϱ νb (s p * x) (c₀ p) (req p) t ∧ X t ≤ x := by
  have h1 : ∀ p t, 0 ≤ Stock.gateU ϱ νb (s p * x) (c₀ p) (req p) t ∧
      Stock.gateU ϱ νb (s p * x) (c₀ p) (req p) t ≤ s p * x := fun p =>
    Stock.gateU_bounds ϱ νb (s p * x) (c₀ p) (req p) hϱ ((hr 0).1.trans (hr 0).2) hνb (hreq p) (hc₀ p).1 (hc₀ p).2
  have h2 : ∀ p t, 0 ≤ Stock.gateAdm ϱ νb (s p * x) (c₀ p) (req p) t := fun p t => by
    unfold Stock.gateAdm; split_ifs; exacts [hreq p _, le_rfl]
  have h3 : ∀ t, 0 ≤ X t ∧ X t ≤ ∑ p, Stock.gateU ϱ νb (s p * x) (c₀ p) (req p) t := by
    intro t
    induction t with
    | zero => exact ⟨hX0, hstart⟩
    | succ t ih =>
      have h4 := hr t
      have h5 : (1 - r t) * X t ≤ (1 - ϱ) * X t := mul_le_mul_of_nonneg_right (by linarith) ih.1
      have h6 := mul_le_mul_of_nonneg_left ih.2 (by linarith : 0 ≤ 1 - ϱ)
      have h7 : ∑ p, ν p t * Stock.gateAdm ϱ νb (s p * x) (c₀ p) (req p) t ≤
          ∑ p, νb * Stock.gateAdm ϱ νb (s p * x) (c₀ p) (req p) t :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hν p t).2 (h2 p t)
      have h8 : 0 ≤ ∑ p, ν p t * Stock.gateAdm ϱ νb (s p * x) (c₀ p) (req p) t :=
        sum_nonneg fun p _ => mul_nonneg (hν p t).1 (h2 p t)
      rw [hX]
      refine ⟨add_nonneg (mul_nonneg (by linarith) ih.1) h8, ?_⟩
      simp_rw [Stock.gateU_succ]
      rw [sum_add_distrib, ← mul_sum]
      linarith
  refine fun t => ⟨(h3 t).1, (h3 t).2, (h3 t).2.trans ?_⟩
  calc _ ≤ ∑ p, s p * x := sum_le_sum fun p _ => (h1 p t).2
    _ = (∑ p, s p) * x := (sum_mul _ _ _).symm
    _ ≤ x := by nlinarith

/-- **What a share is worth (Section S9.13(6)).** Party `p` can add `ϱ s x / νb` in every round, or any less: its gate
admits it, whatever came before and whatever the others do. -/
theorem share_always_served (s ϱ νb x c₀ : ℝ) (req : ℕ → ℝ) (hϱ : 0 ≤ ϱ) (hϱ1 : ϱ ≤ 1) (hνb : 0 < νb)
    (hreq : ∀ t, 0 ≤ req t) (hc₀ : 0 ≤ c₀ ∧ c₀ ≤ s * x) (t : ℕ) (hle : req (t + 1) ≤ ϱ * (s * x) / νb) :
    Stock.gateAdm ϱ νb (s * x) c₀ req t = req (t + 1) := by
  have h1 := (Stock.gateU_bounds ϱ νb (s * x) c₀ req hϱ hϱ1 hνb.le hreq hc₀.1 hc₀.2 t).2
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - ϱ)
  rw [le_div_iff₀ hνb] at hle
  rw [Stock.gateAdm, ite_eq_left (by linarith)]
end Shares

/-! ### (7) Lives -/

section Lives
open RemovalDebit
open GuaranteeStopped (forfeited certHeld)

/-- **Lives: the first deposits charged once (Section S9.13(7), with Proposition 10.5).** Of `J` deposits the first
`Mstar`, a number fixed in advance, are charged once, and meet the premise of the race. The exposure of every later
one is charged round by round: the allotment `a h` covers all their chances of a harm. Then the chance of a harm is at
most the chance that a certificate fails plus `Mstar η / (η + κ) + L₀`, in which `J` does not enter. -/
theorem first_lives_charged_once {α : Type} [Fintype α] (P : Process α) (J Mstar : ℕ) (hJ : Mstar ≤ J)
    (harm caught : Fin J → List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ) (η κ : ℝ) (hη : 0 ≤ η)
    (hκ : 0 < κ) (ha : ∀ h, 0 ≤ a h)
    (hrace : ∀ i h, i.val < Mstar → Reach P h → certHeld G h → forfeited (caught i) h = false →
      κ * raceHarmNext P.law (harm i) h ≤ η * raceCatchNext P.law (harm i) (caught i) h)
    (hround : ∀ h, Reach P h → certHeld G h →
      ∑ i, (if Mstar ≤ i.val ∧ forfeited (caught i) h = false then raceHarmNext P.law (harm i) h else 0) ≤ a h)
    (hspend : ∀ h, Reach P h → certHeld G h → a h ≤ remaining L₀ a h) (hG : G [] = true) (T : ℕ) :
    harmWithin P (anyHarm harm caught fun _ _ => false) T [] ≤
      failWithin P G T [] + Mstar * (η / (η + κ)) + L₀ := by
  classical
  let later : List α → α → Bool := fun h x =>
    decide (∃ i : Fin J, Mstar ≤ i.val ∧ forfeited (caught i) h = false ∧ harm i h x = true)
  have h1 := switch_sound P (fun i : Fin Mstar => harm (Fin.castLE hJ i)) (fun i => caught (Fin.castLE hJ i)) later
    (fun _ _ => true) G L₀ a η κ hη hκ ha (fun i h h2 h3 h4 _ => hrace _ h i.2 h2 h3 h4) (fun h h2 h3 => ?_) hspend hG T
  · rw [Fintype.card_fin] at h1
    refine le_trans (le_of_eq ?_) h1
    congr 1
    funext h x
    rw [Bool.eq_iff_iff]
    simp only [anyHarm, later, Bool.or_false, decide_eq_true_eq, Bool.or_eq_true]
    constructor
    · rintro ⟨i, h2, h3⟩
      rcases lt_or_ge i.val Mstar with h4 | h4
      · exact Or.inl ⟨⟨i.val, h4⟩, h2, h3⟩
      · exact Or.inr ⟨i, h4, h2, h3⟩
    · rintro (⟨i, h2, h3⟩ | ⟨i, -, h2, h3⟩)
      · exact ⟨Fin.castLE hJ i, h2, h3⟩
      · exact ⟨i, h2, h3⟩
  · refine le_trans (b := harmNext P later h) (le_of_eq (by simp)) (le_trans ?_ (hround h h2 h3))
    · have h4 : ∀ x, P.law h x * (if later h x then 1 else 0) ≤ ∑ i : Fin J,
          if Mstar ≤ i.val ∧ forfeited (caught i) h = false then P.law h x * (if harm i h x then 1 else 0) else 0 := by
        intro x
        have hx := P.nonneg h x
        have h5 : ∀ i : Fin J, 0 ≤ if Mstar ≤ i.val ∧ forfeited (caught i) h = false then
            P.law h x * (if harm i h x then 1 else 0) else 0 := fun i => by
          split_ifs <;> simp [hx]
        by_cases h6 : later h x = true
        · obtain ⟨i, h7, h8, h9⟩ := of_decide_eq_true h6
          refine le_trans (le_of_eq ?_) (single_le_sum (fun i _ => h5 i) (mem_univ i))
          simp [h6, h7, h8, h9]
        · rw [ite_eq_right h6, mul_zero]; exact sum_nonneg fun i _ => h5 i
      refine (sum_le_sum fun x _ => h4 x).trans_eq ?_
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      split_ifs
      · rfl
      · exact sum_const_zero

/-- (definition) The accounts of one holder (Section S9.13(7)). It starts with the capital `B`; in round `t` it takes
in `income t`, enters `enter t` identities, each with a deposit `b`, and ends `gone t` of those in force, by exit or
removal, for which it gets back `refund t`, at most the share `1 − s` of their deposits. It never owes. -/
structure Purse (B b s : ℝ) (free income refund : ℕ → ℝ) (enter gone : ℕ → ℕ) : Prop where
  start : free 0 = B
  step : ∀ t, free (t + 1) = free t + income t - b * enter t + refund t
  afford : ∀ t, 0 ≤ free t
  cost : ∀ t, refund t ≤ (1 - s) * b * gone t
  live : ∀ T, ∑ t ∈ range T, gone t ≤ ∑ t ∈ range T, enter t

/-- (helper) What was ever entered, by the capital and all income. -/
theorem identities_held {B b s : ℝ} {free income refund : ℕ → ℝ} {enter gone : ℕ → ℕ}
    (h : Purse B b s free income refund enter gone) (hb : 0 < b) (hs : 0 < s) (hs1 : s ≤ 1) (T : ℕ) :
    (∑ t ∈ range T, enter t : ℕ) ≤ (B + ∑ t ∈ range T, income t) / (s * b) := by
  have h1 : ∀ T, free T = B + ∑ t ∈ range T, income t - b * ∑ t ∈ range T, (enter t : ℝ) + ∑ t ∈ range T, refund t := by
    intro T
    induction T with
    | zero => simp [h.start]
    | succ T ih => simp only [h.step, ih, sum_range_succ]; ring
  have h2 : ∑ t ∈ range T, refund t ≤ (1 - s) * b * ∑ t ∈ range T, (gone t : ℝ) := by
    rw [mul_sum]; exact sum_le_sum fun t _ => h.cost t
  have h3 : (∑ t ∈ range T, (gone t : ℝ)) ≤ ∑ t ∈ range T, (enter t : ℝ) := by exact_mod_cast h.live T
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by linarith : 0 ≤ 1 - s) hb.le)
  have h5 := h.afford T
  rw [h1] at h5
  rw [le_div_iff₀ (by positivity)]
  push_cast
  linarith

/-- **Lives: what a capital holds (Section S9.13(7)).** If each identity costs its holder at least the share `s` of a
deposit `b`, at an exit as at a removal, the capital `B` holds at most `B / (s b)` identities over all time, those in
force included. -/
theorem identities_from_capital {B b s : ℝ} {free refund : ℕ → ℝ} {enter gone : ℕ → ℕ}
    (h : Purse B b s free (fun _ => 0) refund enter gone) (hb : 0 < b) (hs : 0 < s) (hs1 : s ≤ 1) (T : ℕ) :
    (∑ t ∈ range T, enter t : ℕ) ≤ B / (s * b) := by
  simpa using identities_held h hb hs hs1 T

/-- **Lives: with an income (Section S9.13(7)).** With an income of at most `y` a round to each of `m` parties, at
most `(B + T m y) / (s b)` over `T` rounds. -/
theorem identities_with_income {B b s y : ℝ} {m : ℕ} {free income refund : ℕ → ℝ} {enter gone : ℕ → ℕ}
    (h : Purse B b s free income refund enter gone) (hb : 0 < b) (hs : 0 < s) (hs1 : s ≤ 1)
    (hy : ∀ t, income t ≤ m * y) (T : ℕ) :
    (∑ t ∈ range T, enter t : ℕ) ≤ (B + T * m * y) / (s * b) := by
  refine (identities_held h hb hs hs1 T).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  have h1 : ∑ t ∈ range T, income t ≤ ∑ _t ∈ range T, m * y := sum_le_sum fun t _ => hy t
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  linarith
end Lives

end Veil.ShortBoundsII
