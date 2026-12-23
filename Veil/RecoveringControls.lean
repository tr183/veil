/-
veil: release 55, negative controls for `Veil.Recovering` (Section 11). PROOFS, 22 December 2026.
The statements are those of statements/RecoveringControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Recovering

/-!
# Veil.RecoveringControls: negative controls for `Veil.Recovering`

Each control shows that a premise of a theorem in `Veil.Recovering` is needed: every other premise holds on a concrete
case, and the conclusion fails.

1. The 0-or-1 law: `certain_needs_independence`, `round_total_not_enough`, `never_needs_same_law`,
   `mean_level_not_enough`.
2. Random recovery: `mean_balance_not_enough`, `random_never_needs_R_le_one`, `random_certain_needs_R_nonneg`,
   `random_certain_needs_W_nonneg`, `random_certain_needs_independence`.
3. The average work: `fading_not_enough`, `residue_needs_a_floor`, `finite_average_exceeds`,
   `average_needs_not_summable`, `average_limsup_needs_pos`.
4. Uniform recovery: `uniform_needs_a_le_one`, `full_recovery_often_not_enough`.
5. The level to hold: `level_to_hold_needs_continuity`, `level_to_hold_needs_monotone`, `level_to_hold_needs_c_nonneg`.
6. Work that falls: `necessary_needs_independence`, `sufficient_needs_integrable`, `sufficient_needs_every_past`,
   `sufficient_needs_slow_fall`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.Recovering

namespace Veil.RecoveringControls

/-! ### Coins -/

/-- (definition) One coin: `true` with chance `p`. -/
noncomputable def coin (p : unitInterval) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- (helper) The coin's law is a probability measure. -/
instance coin_prob (p : unitInterval) : IsProbabilityMeasure (coin p) := by
  refine ⟨?_⟩
  simp only [coin, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add p.2.1 (by linarith [p.2.2])]
  simp

/-- (helper) The chance that the coin shows `true`. -/
theorem coin_true (p : unitInterval) : coin p {b | b = true} = ENNReal.ofReal p := by
  simp [coin]

/-- (helper) The chance that the coin shows `false`. -/
theorem coin_false (p : unitInterval) : coin p {b | b = false} = ENNReal.ofReal (1 - p) := by
  simp [coin]

/-- (helper) A mean over one coin. -/
theorem coin_integral (p : unitInterval) (f : Bool → ℝ) : ∫ ω, f ω ∂coin p = p * f true + (1 - p) * f false := by
  have h1 : (coin p).real {true} = p := by
    rw [measureReal_def, show ({true} : Set Bool) = {b | b = true} from rfl, coin_true, ENNReal.toReal_ofReal p.2.1]
  have h2 : (coin p).real {false} = 1 - p := by
    rw [measureReal_def, show ({false} : Set Bool) = {b | b = false} from rfl, coin_false,
      ENNReal.toReal_ofReal (by linarith [p.2.2])]
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool, h1, h2]
  simp

/-- (definition) Independent coins, one for each round, each `true` with chance `p`. -/
noncomputable def coins (p : unitInterval) : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coin p

/-- (helper) The law of the coins is a probability measure. -/
instance coins_prob (p : unitInterval) : IsProbabilityMeasure (coins p) := by
  unfold coins; infer_instance

/-- (helper) The coins are independent. -/
theorem coins_indep (p : unitInterval) : iIndepFun (fun (s : ℕ) (ω : ℕ → Bool) => ω s) (coins p) := by
  exact iIndepFun_infinitePi (P := fun _ : ℕ => coin p) (X := fun _ b => b) fun _ => measurable_id

/-- (helper) Each round's coin has the law `coin p`. -/
theorem coins_map (p : unitInterval) (s : ℕ) : (coins p).map (fun ω => ω s) = coin p := by
  exact Measure.infinitePi_map_eval (fun _ : ℕ => coin p) s

/-- (helper) The coins have one law. -/
theorem coins_ident (p : unitInterval) (s : ℕ) :
    IdentDistrib (fun ω : ℕ → Bool => ω s) (fun ω => ω 0) (coins p) (coins p) := by
  exact ⟨(measurable_pi_apply s).aemeasurable, (measurable_pi_apply 0).aemeasurable, by rw [coins_map, coins_map]⟩

/-- (helper) The chance that round `s`'s coin shows `true`. -/
theorem coins_true (p : unitInterval) (s : ℕ) : coins p {ω | ω s = true} = ENNReal.ofReal p := by
  rw [← coin_true p, ← coins_map p s, Measure.map_apply (measurable_pi_apply s) (by measurability)]
  rfl

/-- (helper) The chance that round `s`'s coin shows `false`. -/
theorem coins_false (p : unitInterval) (s : ℕ) : coins p {ω | ω s = false} = ENNReal.ofReal (1 - p) := by
  rw [← coin_false p, ← coins_map p s, Measure.map_apply (measurable_pi_apply s) (by measurability)]
  rfl

/-- (helper) A value reached with a positive chance is at most the essential supremum. -/
theorem le_essSup_of_chance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ≥0∞} {a : ℝ≥0∞}
    (h : μ {ω | a ≤ f ω} ≠ 0) : a ≤ essSup f μ := by
  by_contra hc
  have h1 := ae_lt_of_essSup_lt (not_le.1 hc)
  refine h (measure_mono_null (fun ω hω => ?_) (ae_iff.1 h1))
  simpa using hω

/-- (helper) When nothing is left after the round itself, the level is the round's own contribution. -/
theorem carriedLevel_own {Ω : Type*} (Y : ℕ → ℕ → Ω → ℝ≥0∞) (h : ∀ s k ω, Y s (k + 1) ω = 0) (t : ℕ) (ω : Ω) :
    carriedLevel Y t ω = Y t 0 ω := by
  simp [carriedLevel, sum_range_succ', h]

/-- (helper) The half, as a chance. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- (helper) The half's value. -/
theorem half_val : ((half : unitInterval) : ℝ) = 1 / 2 := by
  rfl

/-! ### 1. The 0-or-1 law -/

/-- **`certain_exceeds` needs independence.** One coin serves all rounds, and a round adds `1` if it shows `true`. The
law is the same in every round and the worst cases sum to `1`, above `1/2`; yet the level ever passes `1/2` with chance
exactly `1/2`, and not for certain. -/
theorem certain_needs_independence :
    ∃ Y : ℕ → ℕ → Bool → ℝ≥0∞, (∀ s k, Measurable (Y s k)) ∧
      (∀ s k, IdentDistrib (Y s k) (Y 0 k) (coin half) (coin half)) ∧
      1 / 2 < ∑' k, essSup (Y 0 k) (coin half) ∧
      coin half {ω | ∃ t, 1 / 2 < carriedLevel Y t ω} = 1 / 2 := by
  let Y : ℕ → ℕ → Bool → ℝ≥0∞ := fun _ k ω => if k = 0 ∧ ω = true then 1 else 0
  have hm : ∀ s k, Measurable (Y s k) := fun s k => measurable_of_finite _
  have hl : ∀ t ω, carriedLevel Y t ω = if ω = true then 1 else 0 := fun t ω => by
    rw [carriedLevel_own Y (fun s k ω => by simp [Y])]; simp [Y]
  refine ⟨Y, hm, fun s k => IdentDistrib.refl (hm 0 k).aemeasurable, ?_, ?_⟩
  · have h1 : (1 : ℝ≥0∞) ≤ essSup (Y 0 0) (coin half) := by
      refine le_essSup_of_chance ?_
      have h2 : {ω : Bool | (1 : ℝ≥0∞) ≤ Y 0 0 ω} = {b | b = true} := by
        ext ω; cases ω <;> simp [Y]
      rw [h2, coin_true, half_val]; simp
    calc (1 / 2 : ℝ≥0∞) < 1 := by simp
      _ ≤ essSup (Y 0 0) (coin half) := h1
      _ ≤ _ := le_tsum (fun k => essSup (Y 0 k) (coin half)) 0
  · have h2 : {ω : Bool | ∃ t, 1 / 2 < carriedLevel Y t ω} = {b | b = true} := by
      ext ω; cases ω <;> simp [hl]
    rw [h2, coin_true, half_val, ENNReal.ofReal_div_of_pos two_pos]; simp

/-- **A sure bound on each round's total is not enough.** The rounds are independent with one law, and what a round
adds over all its ages is exactly `1`: all of it at once, or all of it one round later, by a coin. Yet the level passes
`1` in infinitely many rounds, for certain. The worst cases must be summed age by age. -/
theorem round_total_not_enough :
    ∃ (μ : Measure (ℕ → Bool)) (Y : ℕ → ℕ → (ℕ → Bool) → ℝ≥0∞), (∀ s k, Measurable (Y s k)) ∧
      iIndepFun (fun s ω k => Y s k ω) μ ∧
      (∀ s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) μ μ) ∧
      (∀ s ω, ∑' k, Y s k ω = 1) ∧ ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, 1 < carriedLevel Y t ω := by
  let g : Bool → ℕ → ℝ≥0∞ := fun b k => if (k = 0 ∧ b = true) ∨ (k = 1 ∧ b = false) then 1 else 0
  have hg : Measurable g := measurable_of_finite _
  let Y : ℕ → ℕ → (ℕ → Bool) → ℝ≥0∞ := fun s k ω => g (ω s) k
  have hm : ∀ s k, Measurable (Y s k) := fun s k =>
    ((measurable_pi_apply k).comp hg).comp (measurable_pi_apply s)
  have hind : iIndepFun (fun s ω k => Y s k ω) (coins half) := (coins_indep half).comp (fun _ => g) fun _ => hg
  have hid : ∀ s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) (coins half) (coins half) := fun s =>
    (coins_ident half s).comp hg
  refine ⟨coins half, Y, hm, hind, hid, fun s ω => ?_, ?_⟩
  · rw [tsum_eq_sum (s := range 2) (fun k hk => ?_)]
    · cases h : ω s <;> simp [Y, g, h]
    · have : 2 ≤ k := by simpa [Nat.succ_le_iff] using hk
      simp only [Y, g]; rw [ite_eq_right]; omega
  · refine certain_exceeds Y hm hind (fun s k => (hid s).comp (measurable_pi_apply k)) 1 ?_
    have h0 : (1 : ℝ≥0∞) ≤ essSup (Y 0 0) (coins half) := by
      refine le_essSup_of_chance ?_
      have h2 : {ω : ℕ → Bool | (1 : ℝ≥0∞) ≤ Y 0 0 ω} = {ω | ω 0 = true} := by
        ext ω; cases h : ω 0 <;> simp [Y, g, h]
      rw [h2, coins_true, half_val]; simp
    have h1 : (1 : ℝ≥0∞) ≤ essSup (Y 0 1) (coins half) := by
      refine le_essSup_of_chance ?_
      have h2 : {ω : ℕ → Bool | (1 : ℝ≥0∞) ≤ Y 0 1 ω} = {ω | ω 0 = false} := by
        ext ω; cases h : ω 0 <;> simp [Y, g, h]
      rw [h2, coins_false, half_val]; norm_num
    calc (1 : ℝ≥0∞) < 1 + 1 := by norm_num
      _ ≤ essSup (Y 0 0) (coins half) + essSup (Y 0 1) (coins half) := add_le_add h0 h1
      _ = ∑ k ∈ range 2, essSup (Y 0 k) (coins half) := by simp [sum_range_succ]
      _ ≤ _ := sum_le_tsum _

/-- (helper) Constants are independent. -/
theorem indep_unit {β : Type*} [MeasurableSpace β] (c : ℕ → β) :
    iIndepFun (fun s (_ : Unit) => c s) (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ i ∈ S, c i ∈ sets i
  · have h1 : ⋂ i ∈ S, (fun _ : Unit => c i) ⁻¹' sets i = Set.univ := by
      ext ω; simpa using h
    rw [h1, measure_univ]
    refine (prod_eq_one fun i hi => ?_).symm
    have h2 : (fun _ : Unit => c i) ⁻¹' sets i = Set.univ := by ext ω; simpa using h i hi
    rw [h2, measure_univ]
  · push Not at h
    obtain ⟨i, hi, h1⟩ := h
    have h2 : (fun _ : Unit => c i) ⁻¹' sets i = ∅ := by ext ω; simpa using h1
    rw [prod_eq_zero hi (by rw [h2, measure_empty])]
    exact measure_mono_null (Set.iInter₂_subset i hi) (by rw [h2, measure_empty])

/-- **`never_exceeds` needs one law for all rounds.** Round `s` adds `s`, for certain, and nothing of it is left later.
The rounds are independent, and round `0`'s worst cases sum to `0`; yet the level in round `t` is `t`. -/
theorem never_needs_same_law :
    ∃ Y : ℕ → ℕ → Unit → ℝ≥0∞, iIndepFun (fun s ω k => Y s k ω) (Measure.dirac ()) ∧
      ∑' k, essSup (Y 0 k) (Measure.dirac ()) = 0 ∧ ∀ (t : ℕ) ω, carriedLevel Y t ω = t := by
  let Y : ℕ → ℕ → Unit → ℝ≥0∞ := fun s k _ => if k = 0 then (s : ℝ≥0∞) else 0
  refine ⟨Y, ?_, ?_, fun t ω => ?_⟩
  · exact indep_unit fun s k => if k = 0 then (s : ℝ≥0∞) else 0
  · have h : ∀ k, essSup (Y 0 k) (Measure.dirac ()) = 0 := fun k => by
      have h1 : Y 0 k = fun _ => ⊥ := by funext ω; simp [Y]
      rw [h1]; exact essSup_const_bot
    simp [h]
  · rw [carriedLevel_own Y (fun s k ω => by simp [Y])]; simp [Y]

/-- **A bound on the mean level is not enough.** A round adds a lump of `2` with chance `p`, independently, and nothing
is left the round after. The mean level is `2 p` in every round, as small as one likes, and for every `p > 0` the level
passes `1` in infinitely many rounds, for certain. -/
theorem mean_level_not_enough (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∃ Y : ℕ → ℕ → (ℕ → Bool) → ℝ≥0∞, (∀ s k, Measurable (Y s k)) ∧
      iIndepFun (fun s ω k => Y s k ω) (coins p) ∧
      (∀ s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) (coins p) (coins p)) ∧
      (∀ t, ∫⁻ ω, carriedLevel Y t ω ∂coins p = 2 * ENNReal.ofReal p) ∧
      ∀ᵐ ω ∂coins p, ∃ᶠ t in atTop, 1 < carriedLevel Y t ω := by
  let g : Bool → ℕ → ℝ≥0∞ := fun b k => if k = 0 ∧ b = true then 2 else 0
  have hg : Measurable g := measurable_of_finite _
  let Y : ℕ → ℕ → (ℕ → Bool) → ℝ≥0∞ := fun s k ω => g (ω s) k
  have hm : ∀ s k, Measurable (Y s k) := fun s k =>
    ((measurable_pi_apply k).comp hg).comp (measurable_pi_apply s)
  have hind : iIndepFun (fun s ω k => Y s k ω) (coins p) := (coins_indep p).comp (fun _ => g) fun _ => hg
  have hid : ∀ s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) (coins p) (coins p) := fun s =>
    (coins_ident p s).comp hg
  have hl : ∀ t ω, carriedLevel Y t ω = {ω : ℕ → Bool | ω t = true}.indicator (fun _ => 2) ω := fun t ω => by
    rw [carriedLevel_own Y (fun s k ω => by simp [Y, g])]
    cases h : ω t <;> simp [Y, g, h]
  refine ⟨Y, hm, hind, hid, fun t => ?_, ?_⟩
  · simp only [hl]
    rw [lintegral_indicator (measurableSet_eq_fun (measurable_pi_apply t) measurable_const), lintegral_const,
      Measure.restrict_apply_univ, coins_true]
  · refine certain_exceeds Y hm hind (fun s k => (hid s).comp (measurable_pi_apply k)) 1 ?_
    have h0 : (2 : ℝ≥0∞) ≤ essSup (Y 0 0) (coins p) := by
      refine le_essSup_of_chance ?_
      have h2 : {ω : ℕ → Bool | (2 : ℝ≥0∞) ≤ Y 0 0 ω} = {ω | ω 0 = true} := by
        ext ω; cases h : ω 0 <;> simp [Y, g, h]
      rw [h2, coins_true]; simpa using hp
    calc (1 : ℝ≥0∞) < 2 := by norm_num
      _ ≤ _ := h0
      _ ≤ _ := le_tsum (fun k => essSup (Y 0 k) (coins p)) 0

/-! ### 2. Random recovery -/

/-- (definition) The level that recovers a share `R t` in round `t` and takes `W t`. -/
def runLevel {Ω : Type*} (R W : ℕ → Ω → ℝ) (x0 : ℝ) : ℕ → Ω → ℝ
  | 0, _ => x0
  | t + 1, ω => (1 - R t ω) * runLevel R W x0 t ω + W t ω

/-- **A balance in the mean is not enough.** Half of the level recovers each round, and a round's work adds `1` or `0`
by a fair coin, so the mean addition is exactly half of the threshold `1`, what recovers there. Yet the level passes
`1` in infinitely many rounds, for certain. -/
theorem mean_balance_not_enough :
    ∃ W X : ℕ → (ℕ → Bool) → ℝ, (∀ t, Measurable (W t)) ∧ iIndepFun W (coins half) ∧
      (∀ t, IdentDistrib (W t) (W 0) (coins half) (coins half)) ∧ (∀ t ω, 0 ≤ W t ω) ∧
      (∀ t, ∫ ω, W t ω ∂coins half = 1 / 2 * 1) ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ t ω, X (t + 1) ω = (1 - 1 / 2) * X t ω + W t ω) ∧ ∀ᵐ ω ∂coins half, ∃ᶠ t in atTop, 1 < X t ω := by
  let g : Bool → ℝ := fun b => if b = true then 1 else 0
  have hg : Measurable g := measurable_of_finite _
  let W : ℕ → (ℕ → Bool) → ℝ := fun t ω => g (ω t)
  let R : ℕ → (ℕ → Bool) → ℝ := fun _ _ => 1 / 2
  have hWm : ∀ t, Measurable (W t) := fun t => hg.comp (measurable_pi_apply t)
  have hW0 : ∀ t ω, 0 ≤ W t ω := fun t ω => by simp only [W, g]; split_ifs <;> norm_num
  have hpair : Measurable fun b => ((1 / 2 : ℝ), g b) := measurable_const.prodMk hg
  refine ⟨W, runLevel R W 0, hWm, (coins_indep half).comp (fun _ => g) fun _ => hg,
    fun t => (coins_ident half t).comp hg, hW0, fun t => ?_, fun _ => rfl, fun _ _ => rfl, ?_⟩
  · have h1 : W t = {ω : ℕ → Bool | ω t = true}.indicator fun _ => 1 := by
      funext ω; cases h : ω t <;> simp [W, g, h]
    rw [h1, integral_indicator (measurableSet_eq_fun (measurable_pi_apply t) measurable_const)]
    simp [measureReal_def, coins_true, half_val]
  · refine random_recovery_certain R W (runLevel R W 0) 1 0 (fun _ => measurable_const) hWm
      ((coins_indep half).comp (fun _ b => ((1 / 2 : ℝ), g b)) fun _ => hpair)
      (fun t => (coins_ident half t).comp hpair) (ae_of_all _ fun ω => by simp only [R]; norm_num)
      (ae_of_all _ (hW0 0)) le_rfl (fun _ => rfl) (fun _ _ => rfl) fun h => ?_
    have h2 : {ω : ℕ → Bool | ¬ W 0 ω ≤ R 0 ω * 1} = {ω | ω 0 = true} := by
      ext ω; cases h : ω 0 <;> simp [W, g, R, h]; norm_num
    have h3 := ae_iff.1 h
    rw [h2, coins_true, half_val] at h3
    norm_num at h3

/-- **`random_recovery_never` needs a recovery of at most the whole level.** With `R = 2` and `W = 2` in every round,
`W ≤ R x` at the threshold `x = 1`; but the level goes from `0` to `2`. -/
theorem random_never_needs_R_le_one :
    ∃ X : ℕ → ℝ, X 0 = 0 ∧ (∀ t, X (t + 1) = (1 - 2) * X t + 2) ∧ (2 : ℝ) ≤ 2 * 1 ∧ 1 < X 1 := by
  refine ⟨fun t => runLevel (Ω := Unit) (fun _ _ => 2) (fun _ _ => 2) 0 t (), rfl, fun _ => rfl, by norm_num, ?_⟩
  simp [runLevel]

/-- **`random_recovery_certain` needs `0 ≤ R`.** With `R = -1` and no work, `W ≤ R x` fails at `x = 1`; yet the level
starts at `0` and stays there. -/
theorem random_certain_needs_R_nonneg (X : ℕ → ℝ) (h0 : X 0 = 0) (hX : ∀ t, X (t + 1) = (1 - -1) * X t + 0) :
    ¬ (0 : ℝ) ≤ -1 * 1 ∧ ∀ t, X t ≤ 1 := by
  have h : ∀ t, X t = 0 := fun t => by
    induction t with
    | zero => exact h0
    | succ t ih => rw [hX, ih]; norm_num
  exact ⟨by norm_num, fun t => by rw [h]; norm_num⟩

/-- **`random_recovery_certain` needs `0 ≤ W`.** Nothing recovers, and a round adds `1` with chance `1/3` or takes `1`
away with chance `2/3`, independently. The addition is above `0 = R x` with a positive chance; yet the level falls
without bound, almost surely, and so passes `0` in finitely many rounds only. -/
theorem random_certain_needs_W_nonneg (p : unitInterval) (hp : (p : ℝ) = 1 / 3) :
    ∃ W : ℕ → (ℕ → Bool) → ℝ, (∀ t, Measurable (W t)) ∧ iIndepFun W (coins p) ∧
      (∀ t, IdentDistrib (W t) (W 0) (coins p) (coins p)) ∧ 0 < coins p {ω | 0 < W 0 ω} ∧
      ∀ᵐ ω ∂coins p, Tendsto (fun t => ∑ s ∈ range t, W s ω) atTop atBot := by
  let g : Bool → ℝ := fun b => if b = true then 1 else -1
  have hg : Measurable g := measurable_of_finite _
  let W : ℕ → (ℕ → Bool) → ℝ := fun t ω => g (ω t)
  have hWm : ∀ t, Measurable (W t) := fun t => hg.comp (measurable_pi_apply t)
  have hind : iIndepFun W (coins p) := (coins_indep p).comp (fun _ => g) fun _ => hg
  have hid : ∀ t, IdentDistrib (W t) (W 0) (coins p) (coins p) := fun t => (coins_ident p t).comp hg
  have hW : W 0 = fun ω => {ω : ℕ → Bool | ω 0 = true}.indicator (fun _ => (2 : ℝ)) ω - 1 := by
    funext ω; cases h : ω 0 <;> simp [W, g, h]; norm_num
  have hi : Integrable ({ω : ℕ → Bool | ω 0 = true}.indicator fun _ => (2 : ℝ)) (coins p) :=
    (integrable_const _).indicator (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)
  have hmean : ∫ ω, W 0 ω ∂coins p = -(1 / 3) := by
    rw [hW, integral_sub hi (integrable_const _),
      integral_indicator (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    simp [measureReal_def, coins_true, hp]; norm_num
  refine ⟨W, hWm, hind, hid, ?_, ?_⟩
  · have h2 : {ω : ℕ → Bool | 0 < W 0 ω} = {ω | ω 0 = true} := by
      ext ω; cases h : ω 0 <;> simp [W, g, h]
    rw [h2, coins_true, hp]; norm_num
  · have hint : Integrable (W 0) (coins p) := by rw [hW]; exact hi.sub (integrable_const _)
    filter_upwards [strong_law_ae_real W hint (fun i j hij => hind.indepFun hij) hid] with ω hω
    rw [hmean] at hω
    have h1 : Tendsto (fun n : ℕ => (∑ i ∈ range n, W i ω) / n * n) atTop atBot :=
      hω.neg_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp

/-- **`random_recovery_certain` needs independence.** Nothing recovers, and one fair coin decides for all rounds whether
each adds `1` or nothing. The addition passes `R x = 0` with a positive chance; yet with chance `1/2` the level stays
at `0`, below the threshold `1/2`. -/
theorem random_certain_needs_independence :
    ∃ W X : ℕ → Bool → ℝ, (∀ t, IdentDistrib (W t) (W 0) (coin half) (coin half)) ∧ (∀ t ω, 0 ≤ W t ω) ∧
      0 < coin half {ω | 0 * (1 / 2) < W 0 ω} ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ t ω, X (t + 1) ω = (1 - 0) * X t ω + W t ω) ∧ coin half {ω | ∀ t, X t ω = 0} = 1 / 2 := by
  let W : ℕ → Bool → ℝ := fun _ ω => if ω = true then 1 else 0
  have hX : ∀ (t : ℕ) (ω : Bool), runLevel (fun _ _ => 0) W 0 t ω = if ω = true then (t : ℝ) else 0 := by
    intro t ω
    induction t with
    | zero => simp [runLevel]
    | succ t ih => rw [runLevel, ih]; cases ω <;> simp [W]
  refine ⟨W, runLevel (fun _ _ => 0) W 0, fun t => IdentDistrib.refl (measurable_of_finite _).aemeasurable,
    fun t ω => by simp only [W]; split_ifs <;> norm_num, ?_, fun _ => rfl, fun _ _ => rfl, ?_⟩
  · have h2 : {ω : Bool | 0 * (1 / 2) < W 0 ω} = {b | b = true} := by
      ext ω; cases ω <;> simp [W]
    rw [h2, coin_true, half_val]; norm_num
  · have h2 : {ω : Bool | ∀ t, runLevel (fun _ _ => 0) W 0 t ω = 0} = {b | b = false} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hX]
      cases ω
      · simp
      · simp only [ite_true, Bool.true_eq_false, iff_false, not_forall]
        exact ⟨1, by norm_num⟩
    rw [h2, coin_false, half_val, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos two_pos]; simp

/-! ### 3. The average work -/

/-- **Fading is not enough for constant work.** With the residue `h k = 1 / (k + 1)` every dose fades to nothing; yet
every constant work `w > 0` passes the threshold `1`. -/
theorem fading_not_enough :
    Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) ∧
      ∀ w : ℝ, 0 < w → ∃ t : ℕ, 1 < ∑ s ∈ range (t + 1), 1 / (((t - s : ℕ) : ℝ) + 1) * w := by
  refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, fun w hw => ?_⟩
  have h1 := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨n, hn⟩ := ((h1.eventually_gt_atTop (1 / w)).and (eventually_ge_atTop 1)).exists
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  refine ⟨t, ?_⟩
  have h2 := sum_range_reflect (fun k : ℕ => 1 / ((k : ℝ) + 1)) (t + 1)
  rw [← sum_mul]
  have h3 : ∑ s ∈ range (t + 1), 1 / (((t - s : ℕ) : ℝ) + 1) = ∑ k ∈ range (t + 1), 1 / ((k : ℝ) + 1) := by
    rw [← h2]; exact sum_congr rfl fun s _ => by simp
  rw [h3]
  exact (div_lt_iff₀ hw).1 hn.1

/-- (helper) The level of constant work `1/2` when half of each dose is left after each round. -/
theorem halving_level (t : ℕ) : ∑ s ∈ range (t + 1), (1 / 2 : ℝ) ^ (t - s) * (1 / 2) = 1 - (1 / 2) ^ (t + 1) := by
  have h2 := sum_range_reflect (fun k : ℕ => (1 / 2 : ℝ) ^ k) (t + 1)
  have h3 : ∑ s ∈ range (t + 1), (1 / 2 : ℝ) ^ (t - s) = ∑ k ∈ range (t + 1), (1 / 2 : ℝ) ^ k := by
    rw [← h2]; exact sum_congr rfl fun s _ => by simp
  rw [← sum_mul, h3, geom_sum_eq (by norm_num)]
  ring

/-- **`total_work_le_of_residue` needs a floor under the residue.** With `h k = 2^(-k)`, above `0` at every age, constant
work `1/2` keeps the level at most `1` in every round, and the total work has no bound. -/
theorem residue_needs_a_floor :
    (∀ k : ℕ, 0 < (1 / 2 : ℝ) ^ k) ∧ (∀ t : ℕ, ∑ s ∈ range (t + 1), (1 / 2 : ℝ) ^ (t - s) * (1 / 2) ≤ 1) ∧
      Tendsto (fun T : ℕ => ∑ _s ∈ range T, (1 / 2 : ℝ)) atTop atTop := by
  refine ⟨fun k => by positivity, fun t => ?_, ?_⟩
  · rw [halving_level]
    have : (0 : ℝ) < (1 / 2) ^ (t + 1) := by positivity
    linarith
  · simp only [sum_const, card_range, nsmul_eq_mul]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num)

/-- **The average bound is a bound in the long run.** With `h k = 2^(-k)`, one unit of work in round `0` and none later
keeps the level at most `1`; at `T = 1` the average work is `1`, above `x / ∑ h = 1/2`. -/
theorem finite_average_exceeds :
    (∀ t : ℕ, ∑ s ∈ range (t + 1), (1 / 2 : ℝ) ^ (t - s) * (if s = 0 then 1 else 0) ≤ 1) ∧
      1 / ∑' k : ℕ, (1 / 2 : ℝ) ^ k < (∑ s ∈ range 1, if s = 0 then (1 : ℝ) else 0) / (1 : ℕ) := by
  refine ⟨fun t => ?_, ?_⟩
  · rw [sum_eq_single 0 (fun _ _ hs => by simp [hs]) (by simp)]
    simpa using pow_le_one₀ (n := t) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  · rw [tsum_geometric_two]; norm_num

/-- **`average_tendsto_zero` needs a sum that is not finite.** With `h k = 2^(-k)` and constant work `1/2`, the level is
at most `1` in every round, and the average work is `1/2` forever. -/
theorem average_needs_not_summable :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) ∧
      (∀ t : ℕ, ∑ s ∈ range (t + 1), (1 / 2 : ℝ) ^ (t - s) * (1 / 2) ≤ 1) ∧
      ∀ T : ℕ, 0 < T → (∑ _s ∈ range T, (1 / 2 : ℝ)) / T = 1 / 2 := by
  refine ⟨summable_geometric_two, residue_needs_a_floor.2.1, fun T hT => ?_⟩
  have : (T : ℝ) ≠ 0 := by positivity
  simp only [sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- **`average_limsup_le` needs `0 < ∑ h`.** If nothing is left of any work, `h = 0`, any work keeps the level at `0`.
Here work is `1` in every round and the threshold is `0`: the average is `1`, and Lean's `x / ∑ h` is `0 / 0 = 0`. -/
theorem average_limsup_needs_pos :
    (∀ t : ℕ, ∑ _s ∈ range (t + 1), (0 : ℝ) * 1 ≤ 0) ∧ (0 : ℝ) / ∑' _k : ℕ, (0 : ℝ) = 0 ∧
      ∀ T : ℕ, 0 < T → (∑ _s ∈ range T, (1 : ℝ)) / T = 1 := by
  refine ⟨fun t => by simp, by simp, fun T hT => ?_⟩
  have : (T : ℝ) ≠ 0 := by positivity
  simp [this]

/-! ### 4. Uniform recovery -/

/-- **`level_le_of_uniform` needs shares of at most `1`.** Let nothing be left in even rounds, and `j` times the level in
an odd round `j`. Every window of two rounds then leaves `0`, so the bound with `N = 2` and `q = 1/2` would be `4`; yet
the level in round `t = 2 n + 1` is `t + 1`. -/
theorem uniform_needs_a_le_one :
    ∃ a S : ℕ → ℝ, (∀ j, 0 ≤ a j) ∧ S 0 = 1 ∧ (∀ t, S (t + 1) = 1 + a (t + 1) * S t) ∧
      (∀ s, ∏ j ∈ range 2, a (s + 1 + j) ≤ 1 / 2) ∧ ∀ n : ℕ, S (2 * n + 1) = 2 * n + 2 := by
  let a : ℕ → ℝ := fun j => if j % 2 = 0 then 0 else j
  let S : ℕ → ℝ := fun t => if t % 2 = 0 then 1 else t + 1
  refine ⟨a, S, fun j => ?_, by simp [S], fun t => ?_, fun s => ?_, fun n => ?_⟩
  · simp only [a]; split_ifs <;> positivity
  · rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have h1 : (t + 1) % 2 = 1 := by omega
      simp [a, S, h, h1]; ring
    · have h1 : (t + 1) % 2 = 0 := by omega
      simp [a, S, h, h1]
  · rcases Nat.mod_two_eq_zero_or_one s with h | h
    · have h1 : (s + 1 + 1) % 2 = 0 := by omega
      simp [prod_range_succ, a, h1]
    · have h1 : (s + 1) % 2 = 0 := by omega
      simp [prod_range_succ, a, h1]
  · have h1 : (2 * n + 1) % 2 = 1 := by omega
    simp only [S, h1]; push_cast; ring_nf

open Classical in
/-- **Full recovery again and again is not enough.** Let everything recover in the rounds that are powers of two, and
nothing in the others. The level returns to one dose infinitely often; yet before each such round `2^(n+1)` it has
reached `2^n`, so it has no bound. The gaps between good rounds must be bounded. -/
theorem full_recovery_often_not_enough :
    ∃ a S : ℕ → ℝ, (∀ j, a j = 0 ∨ a j = 1) ∧ (∀ n : ℕ, a (2 ^ n) = 0) ∧ S 0 = 1 ∧
      (∀ t, S (t + 1) = 1 + a (t + 1) * S t) ∧ ∀ n : ℕ, S (2 ^ (n + 1) - 1) = 2 ^ n := by
  let a : ℕ → ℝ := fun j => if ∃ n, j = 2 ^ n then 0 else 1
  let S : ℕ → ℝ := fun t => Nat.rec 1 (fun t s => 1 + a (t + 1) * s) t
  have hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t := fun t => rfl
  have ha : ∀ n : ℕ, a (2 ^ n) = 0 := fun n => ite_eq_left ⟨n, rfl⟩
  have hb : ∀ n i : ℕ, 0 < i → i < 2 ^ n → a (2 ^ n + i) = 1 := by
    intro n i h0 h1
    refine ite_eq_right ?_
    rintro ⟨m, hm⟩
    have h2 : 2 ^ n < 2 ^ m := by omega
    have h3 : 2 ^ m < 2 ^ (n + 1) := by rw [pow_succ]; omega
    have h4 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h2
    have h5 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h3
    omega
  have hs : ∀ n i : ℕ, i < 2 ^ n → S (2 ^ n + i) = i + 1 := by
    intro n i
    induction i with
    | zero =>
      intro _
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 := ⟨2 ^ n - 1, by have := Nat.one_le_two_pow (n := n); omega⟩
      have h1 := ha n
      rw [hm] at h1
      rw [Nat.add_zero, hm, hS, h1]; norm_num
    | succ i ih =>
      intro h
      rw [← Nat.add_assoc, hS, ih (by omega), Nat.add_assoc, hb n (i + 1) (by omega) h]; push_cast; ring
  refine ⟨a, S, fun j => ?_, ha, rfl, hS, fun n => ?_⟩
  · simp only [a]; split_ifs <;> simp
  · have h1 := Nat.one_le_two_pow (n := n)
    have h2 : 2 ^ (n + 1) - 1 = 2 ^ n + (2 ^ n - 1) := by rw [pow_succ]; omega
    rw [h2, hs n _ (by omega), Nat.cast_sub h1]; push_cast; ring

/-! ### 5. The level to hold -/

/-- **`level_to_hold` needs continuity.** Let half the level recover below `1`, and nothing at `1`. Constant work `1/2`
from `0` gives the levels `1 - 2^(-t)`, below the threshold `1` forever, and no level up to `1` recovers `1/2`. -/
theorem level_to_hold_needs_continuity :
    ¬ ∀ (r : ℝ → ℝ) (x x0 c : ℝ) (X : ℕ → ℝ), (∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y) →
      MonotoneOn (fun y => y - r y) (Set.Icc 0 x) → x0 ∈ Set.Icc 0 x → 0 ≤ c → X 0 = x0 →
      (∀ t, X t ≤ x → X (t + 1) = X t - r (X t) + c) → ((∀ t, X t ≤ x) ↔ ∃ y ∈ Set.Icc x0 x, c ≤ r y) := by
  intro h
  let r : ℝ → ℝ := fun y => if y < 1 then y / 2 else 0
  have h1 := (h r 1 0 (1 / 2) (fun t => 1 - (1 / 2) ^ t) (fun y hy => ?_) (fun y hy z hz hyz => ?_)
    ⟨le_rfl, zero_le_one⟩ (by norm_num) (by simp) (fun t _ => ?_)).1 fun t => ?_
  · obtain ⟨y, hy, h2⟩ := h1
    simp only [r] at h2
    split_ifs at h2 with h3
    · linarith
    · norm_num at h2
  · simp only [r]; split_ifs <;> constructor <;> linarith [hy.1]
  · simp only [r]
    split_ifs <;> linarith [hy.1, hy.2, hz.1, hz.2]
  · have h2 : (0 : ℝ) < (1 / 2) ^ t := by positivity
    simp only [r]
    rw [ite_eq_left (by linarith), pow_succ]; ring
  · have h2 : (0 : ℝ) < (1 / 2) ^ t := by positivity
    change 1 - (1 / 2 : ℝ) ^ t ≤ 1
    linarith

/-- **`level_to_hold` needs `y - r y` not to fall.** Let recovery be a narrow peak of height `3/4` at the level `3/4`.
Constant work `1/2` is recovered there; but from `0` the levels are `0`, `1/2`, `1`, and `3/2`: the level jumps over the
peak. -/
theorem level_to_hold_needs_monotone :
    ¬ ∀ (r : ℝ → ℝ) (x x0 c : ℝ) (X : ℕ → ℝ), ContinuousOn r (Set.Icc 0 x) →
      (∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y) → x0 ∈ Set.Icc 0 x → 0 ≤ c → X 0 = x0 →
      (∀ t, X t ≤ x → X (t + 1) = X t - r (X t) + c) → ((∀ t, X t ≤ x) ↔ ∃ y ∈ Set.Icc x0 x, c ≤ r y) := by
  intro h
  let r : ℝ → ℝ := fun y => max 0 (3 / 4 - 6 * |y - 3 / 4|)
  let X : ℕ → ℝ := fun t => Nat.rec 0 (fun _ s => s - r s + 1 / 2) t
  have hX : ∀ t, X (t + 1) = X t - r (X t) + 1 / 2 := fun _ => rfl
  have h1 := (h r 1 0 (1 / 2) X (by fun_prop) (fun y hy => ⟨le_max_left _ _, max_le hy.1 ?_⟩)
    ⟨le_rfl, zero_le_one⟩ (by norm_num) rfl fun t _ => hX t).2
    ⟨3 / 4, ⟨by norm_num, by norm_num⟩, by simp only [r]; norm_num⟩
  · have h0 : X 0 = 0 := rfl
    have r0 : r 0 = 0 := by simp only [r]; norm_num [abs_of_neg]
    have r1 : r (1 / 2) = 0 := by simp only [r]; norm_num [abs_of_neg]
    have r2 : r 1 = 0 := by simp only [r]; norm_num [abs_of_pos]
    have e1 : X 1 = 1 / 2 := (hX 0).trans (by rw [h0, r0]; norm_num)
    have e2 : X 2 = 1 := (hX 1).trans (by rw [e1, r1]; norm_num)
    have e3 : X 3 = 3 / 2 := (hX 2).trans (by rw [e2, r2]; norm_num)
    have := h1 3
    rw [e3] at this
    norm_num at this
  · rcases abs_cases (y - 3 / 4) with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2] <;> linarith

/-- **`level_to_hold` needs work that is not negative.** Let nothing recover at levels from `0` up, and let the level
rise by `100` from any level below `0`. With `c = -1` the levels are `0`, `-1`, and `98`, past the threshold `1`, though
`r 0 = 0` is above `c`. -/
theorem level_to_hold_needs_c_nonneg :
    ¬ ∀ (r : ℝ → ℝ) (x x0 c : ℝ) (X : ℕ → ℝ), ContinuousOn r (Set.Icc 0 x) →
      (∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y) → MonotoneOn (fun y => y - r y) (Set.Icc 0 x) → x0 ∈ Set.Icc 0 x →
      X 0 = x0 → (∀ t, X t ≤ x → X (t + 1) = X t - r (X t) + c) →
      ((∀ t, X t ≤ x) ↔ ∃ y ∈ Set.Icc x0 x, c ≤ r y) := by
  intro h
  let r : ℝ → ℝ := fun y => if 0 ≤ y then 0 else -100
  have hr : ∀ y ∈ Set.Icc (0 : ℝ) 1, r y = 0 := fun y hy => ite_eq_left hy.1
  let X : ℕ → ℝ := fun t => Nat.rec 0 (fun _ s => s - r s + -1) t
  have hX : ∀ t, X (t + 1) = X t - r (X t) + -1 := fun _ => rfl
  have h1 := (h r 1 0 (-1) X (continuousOn_const.congr hr) (fun y hy => by rw [hr y hy]; exact ⟨le_rfl, hy.1⟩)
    (fun y hy z hz hyz => by simp only [hr y hy, hr z hz]; linarith) ⟨le_rfl, zero_le_one⟩ rfl fun t _ => hX t).2
    ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hr 0 ⟨le_rfl, zero_le_one⟩]; norm_num⟩
  have h0 : X 0 = 0 := rfl
  have e1 : X 1 = -1 := (hX 0).trans (by rw [h0, hr 0 ⟨le_rfl, zero_le_one⟩]; norm_num)
  have e2 : X 2 = 98 := (hX 1).trans (by rw [e1]; simp only [r]; norm_num)
  have := h1 2
  rw [e2] at this
  norm_num at this

/-! ### 6. Work that falls -/

/-- **`log_decline_necessary` needs independence.** One fair coin decides for all rounds whether each dose is `2` or `0`,
and work is `1` in every round. The chances that a dose passes the threshold `1` add to infinity; yet with chance `1/2`
nothing ever crosses. -/
theorem necessary_needs_independence :
    ∃ W : ℕ → Bool → ℝ, (∀ t, Measurable (W t)) ∧ (∀ t, IdentDistrib (W t) (W 0) (coin half) (coin half)) ∧
      ∑' _t : ℕ, coin half {ω | 1 / 1 < W 0 ω} = ∞ ∧ coin half {ω | ∀ t, 1 * W t ω ≤ 1} = 1 / 2 := by
  let W : ℕ → Bool → ℝ := fun _ ω => if ω = true then 2 else 0
  refine ⟨W, fun _ => measurable_of_finite _, fun _ => IdentDistrib.refl (measurable_of_finite _).aemeasurable, ?_, ?_⟩
  · have h2 : {ω : Bool | 1 / 1 < W 0 ω} = {b | b = true} := by
      ext ω; cases ω <;> simp [W]
    rw [h2, coin_true, half_val]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  · have h2 : {ω : Bool | ∀ t, 1 * W t ω ≤ 1} = {b | b = false} := by
      ext ω; cases ω <;> simp [W]
    rw [h2, coin_false, half_val, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ENNReal.ofReal_div_of_pos two_pos]; simp

/-- (definition) The law on `ℕ` that gives `n` the chance `2^(-(n+1))`. -/
noncomputable def geo : Measure ℕ := Measure.sum fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n

/-- (helper) It is a probability measure. -/
instance geo_prob : IsProbabilityMeasure geo := by
  refine ⟨?_⟩
  rw [geo, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- (helper) The chance of more than `2` is `1/8`. -/
theorem geo_tail : geo.real {n : ℕ | (2 : ℝ) < n} = 1 / 8 := by
  have h1 : {n : ℕ | (2 : ℝ) < n} = {n : ℕ | n < 3}ᶜ := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  rw [h1, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet, measureReal_def, geo,
    Measure.sum_apply _ (Set.to_countable _).measurableSet, tsum_eq_sum (s := range 3) fun n hn => ?_]
  · simp only [sum_range_succ, sum_range_zero, smul_apply, smul_eq_mul]
    simp [ENNReal.toReal_add]
    norm_num
  · have : ¬ n < 3 := by simpa using hn
    simp [this]

/-- **`log_decline_sufficient` needs the exponential moment to exist.** The dose of every round is one draw `n`, with
chance `2^(-(n+1))`; `θ = ln 4`, `φ = 1`, nothing carries over, and work is `1` in every round. The moment `E[4^n]` is
infinite, and Lean's conditional mean of a function that is not integrable is `0`, so `hcond` holds and says nothing.
The chance of passing `2` in the first round is `1/8`; the bound would be `4^(-2) = 1/16`. -/
theorem sufficient_needs_integrable :
    ∃ (F : Filtration ℕ (inferInstance : MeasurableSpace ℕ)) (W X : ℕ → ℕ → ℝ),
      (∀ t, Measurable[F (t + 1)] (W t)) ∧ (∀ t ω, 0 ≤ W t ω) ∧
      (∀ t, geo[fun ω => Real.exp (Real.log 4 * W t ω) | F t] ≤ᵐ[geo] fun _ => 1) ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ t ω, X (t + 1) ω = 0 * X t ω + 1 * W t ω) ∧
      (1 : ℝ) ^ (1 / (1 - 0 / 1) : ℝ) * Real.exp (-(Real.log 4 * 2 / 1)) < geo.real {ω | 2 < X 1 ω} := by
  let W : ℕ → ℕ → ℝ := fun _ n => n
  have h4 : ∀ n : ℕ, Real.exp (Real.log 4 * n) = 4 ^ n := fun n => by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hni : ¬ Integrable (fun n : ℕ => Real.exp (Real.log 4 * (n : ℝ))) geo := by
    intro hi
    have h1 := hi.hasFiniteIntegral
    rw [HasFiniteIntegral, geo, lintegral_sum_measure] at h1
    refine absurd h1 (not_lt.2 (top_le_iff.2 ?_).ge)
    refine top_le_iff.1 ((ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 2⁻¹) (by simp)).ge.trans
      (tsum_le_tsum fun n => ?_))
    rw [lintegral_smul_measure, lintegral_dirac, h4, smul_eq_mul]
    have e : ‖(4 : ℝ) ^ n‖ₑ = 4 ^ n := by
      rw [eNorm_pow]; congr 1
    rw [e, pow_succ, mul_comm ((2⁻¹ : ℝ≥0∞) ^ n), mul_assoc, ← mul_pow]
    have : (1 : ℝ≥0∞) ≤ (2⁻¹ * 4) ^ n := by
      refine one_le_pow₀ ?_
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
      norm_num
    calc (2⁻¹ : ℝ≥0∞) = 2⁻¹ * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  refine ⟨⟨fun _ => ⊤, fun _ _ _ => le_rfl, fun _ => le_rfl⟩, W, runLevel (fun _ _ => 1) W 0,
    fun _ => measurable_from_top, fun _ n => Nat.cast_nonneg n, fun t => ?_, fun _ => rfl, fun t ω => ?_, ?_⟩
  · rw [condExp_of_not_integrable hni]
    exact ae_of_all _ fun _ => zero_le_one
  · simp [runLevel]
  · have h1 : {ω : ℕ | 2 < runLevel (fun _ _ => 1) W 0 1 ω} = {n : ℕ | (2 : ℝ) < n} := by
      ext n; simp [runLevel, W]
    rw [h1, geo_tail, Real.one_rpow, show -(Real.log 4 * 2 / 1) = -(Real.log 4 * ((2 : ℕ) : ℝ)) by norm_num,
      Real.exp_neg, h4]
    norm_num

/-- **`log_decline_sufficient` needs the moment bound given every past.** One draw serves all rounds: the dose is `8`
with chance `1/256` and `0` otherwise. The mean of `2^W` is `511/256`, at most `φ = 2`, in every round; but not given
the first dose. Half of the level carries over and work is `1`. The level after two rounds is `12`, above `11`, with
chance `1/256`; the bound would be `2^2 · 2^(-11) = 1/512`. -/
theorem sufficient_needs_every_past (p : unitInterval) (hp : (p : ℝ) = 1 / 256) :
    ∃ W X : ℕ → Bool → ℝ, (∀ t ω, 0 ≤ W t ω) ∧
      (∀ t, Integrable (fun ω => Real.exp (Real.log 2 * W t ω)) (coin p)) ∧
      (∀ t, ∫ ω, Real.exp (Real.log 2 * W t ω) ∂coin p ≤ 2) ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ t ω, X (t + 1) ω = 1 / 2 * X t ω + 1 * W t ω) ∧
      (2 : ℝ) ^ (1 / (1 - 1 / 2 / 1) : ℝ) * Real.exp (-(Real.log 2 * 11 / 1)) < (coin p).real {ω | 11 < X 2 ω} := by
  let W : ℕ → Bool → ℝ := fun _ ω => if ω = true then 8 else 0
  have h2 : ∀ n : ℕ, Real.exp (Real.log 2 * n) = 2 ^ n := fun n => by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  refine ⟨W, runLevel (fun _ _ => 1 / 2) W 0, fun t ω => by simp only [W]; split_ifs <;> norm_num,
    fun t => Integrable.of_finite, fun t => ?_, fun _ => rfl, fun t ω => ?_, ?_⟩
  · have h8 := h2 8
    push_cast at h8
    rw [coin_integral, hp]
    simp only [W, ite_true, Bool.false_eq_true, ite_false, h8, mul_zero, Real.exp_zero]
    norm_num
  · simp only [runLevel]; ring
  · have h3 : {ω : Bool | 11 < runLevel (fun _ _ => 1 / 2) W 0 2 ω} = {b | b = true} := by
      ext ω; cases ω <;> simp [runLevel, W]; norm_num
    rw [h3, measureReal_def, coin_true, hp, ENNReal.toReal_ofReal (by norm_num),
      show -(Real.log 2 * 11 / 1) = -(Real.log 2 * ((11 : ℕ) : ℝ)) by norm_num, Real.exp_neg, h2,
      show (1 / (1 - 1 / 2 / 1) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num

/-- **`log_decline_sufficient` needs work that does not fall too fast.** Every dose is `1`, `θ = ln 2`, `φ = 2`, and half
of the level carries over; work is `1` in the first round and `1/100` later, so that `β = 1` breaks `β w_t ≤ w_{t+1}`.
The level after two rounds is `51/100`, above `x = 1/4`, for certain; the bound would be `2^2 · 2^(-25) < 1`. What the
first round left is not small beside the second round's work. -/
theorem sufficient_needs_slow_fall :
    ∃ w X : ℕ → ℝ, (∀ t, 0 < w t) ∧ X 0 = 0 ∧ (∀ t, X (t + 1) = 1 / 2 * X t + w t * 1) ∧
      Real.exp (Real.log 2 * 1) ≤ 2 ∧ ¬ (∀ t, 1 * w t ≤ w (t + 1)) ∧ 1 / 4 < X 2 ∧
      (2 : ℝ) ^ (1 / (1 - 1 / 2 / 1) : ℝ) * Real.exp (-(Real.log 2 * (1 / 4) / w 1)) < 1 := by
  let w : ℕ → ℝ := fun t => if t = 0 then 1 else 1 / 100
  let X : ℕ → ℝ := fun t => Nat.rec 0 (fun t s => 1 / 2 * s + w t * 1) t
  refine ⟨w, X, fun t => by simp only [w]; split_ifs <;> norm_num, rfl, fun _ => rfl, ?_, fun h => ?_, ?_, ?_⟩
  · rw [mul_one, Real.exp_log (by norm_num)]
  · have := h 0
    simp [w] at this
    norm_num at this
  · change 1 / 4 < 1 / 2 * (1 / 2 * 0 + w 0 * 1) + w 1 * 1
    simp only [w]; norm_num
  · have h1 : -(Real.log 2 * (1 / 4) / w 1) = -(((25 : ℕ) : ℝ) * Real.log 2) := by simp only [w]; norm_num; ring
    rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num),
      show (1 / (1 - 1 / 2 / 1) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num

end Veil.RecoveringControls
