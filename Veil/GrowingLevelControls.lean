/-
veil: release 56, negative controls for `Veil.GrowingLevel` (Propositions 11.25 and 11.15(d)). PROOFS, 23 December 2026.
The statements are those of statements/GrowingLevelControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.GrowingLevel

/-!
# Veil.GrowingLevelControls: each premise of Proposition 11.25 is needed

1. Part (a) needs maps that keep the order of levels: `order_needed`.
2. Part (b) needs continuity from the left (`left_continuity_needed`) and rounds that are independent
   (`independence_needed`).
3. Part (c) needs the bound on the growth (`moment_needed`) and a power of at most one (`power_at_most_one_needed`). Its
   bound is attained (`crossing_bound_attained`).
4. Proposition 11.15(d) says nothing of rounds that open with a failed certificate (`failed_certificates_uncounted`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
open Veil.GrowingLevel

namespace Veil.GrowingLevelControls
/-- (definition) Halfway to `1` from every level below `1`, and `2` from `1` on. It is not continuous from the left at
`1`. -/
noncomputable def jump (y : ℝ≥0) : ℝ≥0 := if y < 1 then (y + 1) / 2 else 2

/-- **Continuity from the left is needed (control for Proposition 11.25(b)).** `jump` is nondecreasing and takes every
level in `[0, 1]` strictly higher, so that no level there is kept, and yet the level from empty never reaches `1`. -/
theorem left_continuity_needed : Monotone jump ∧ (∀ y ≤ 1, y < jump y) ∧ jump 1 = 2 ∧
    ∀ (Ω : Type) (ω : Ω) t, level (fun _ (_ : Ω) => jump) (fun _ => 0) t ω < 1 := by
  have hmid : ∀ y : ℝ≥0, y < 1 → (y + 1) / 2 < 1 := fun y hy => by
    rw [div_lt_one two_pos, ← one_add_one_eq_two]; exact add_lt_add_left hy 1
  refine ⟨fun y z hyz => ?_, fun y hy => ?_, by simp [jump], fun Ω ω t => ?_⟩
  · by_cases hz : z < 1
    · rw [jump, jump, ite_eq_left hz, ite_eq_left (hyz.trans_lt hz)]
      exact div_le_div_of_nonneg_right (add_le_add hyz le_rfl) two_pos.le
    · rw [jump, jump, ite_eq_right hz]
      by_cases hy : y < 1
      · rw [ite_eq_left hy]; exact (hmid y hy).le.trans one_le_two
      · rw [ite_eq_right hy]
  · by_cases h : y < 1
    · rw [jump, ite_eq_left h, lt_div_iff₀ two_pos, mul_two]; exact add_lt_add_right h y
    · rw [jump, ite_eq_right h]; exact hy.trans_lt one_lt_two
  · induction t with
    | zero => simp [level]
    | succ t ih => simp only [level, jump, ite_eq_left ih]; exact hmid _ ih

/-- **The order of levels is needed (control for Proposition 11.25(a)).** The continuous map `y ↦ 2 − y` keeps the
level `1`, and yet from empty it leads above `1` in one round. -/
theorem order_needed : ∃ f : ℝ≥0 → ℝ≥0, f 1 ≤ 1 ∧ Continuous f ∧
    ∀ (Ω : Type) (ω : Ω), 1 < level (fun _ (_ : Ω) => f) (fun _ => 0) 1 ω := by
  exact ⟨fun y => 2 - y, by rw [tsub_le_iff_right, one_add_one_eq_two], continuous_const.sub continuous_id,
    fun Ω ω => by simp [level]⟩

/-- (definition) A fair coin. -/
noncomputable def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- (helper) The chance of an event of a fair coin. -/
theorem coin_apply (A : Set Bool) (hA : MeasurableSet A) :
    coin A = 2⁻¹ * (A.indicator 1 true + A.indicator 1 false) := by
  rw [coin, _root_.smul_apply, _root_.add_apply, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA, smul_eq_mul]

/-- (helper) A fair coin is a probability. -/
theorem coin_prob : IsProbabilityMeasure coin := by
  exact ⟨by rw [coin_apply _ MeasurableSet.univ]; simp [one_add_one_eq_two, ENNReal.inv_mul_cancel]⟩

/-- **Independence is needed (control for Proposition 11.25(b)).** One toss decides for all rounds whether the level
doubles or halves, and each round adds `b > 0`. The maps have one law, and no level is kept almost surely, but on
tails, which have chance one half, the level never exceeds `2 b`. -/
theorem independence_needed (b x : ℝ≥0) (hb : 0 < b) (hx : 2 * b ≤ x) :
    let f : ℕ → Bool → ℝ≥0 → ℝ≥0 := fun _ ω y => (if ω then 2 else 2⁻¹) * y + b
    (∀ t, IdentDistrib (f t) (f 0) coin coin) ∧ (∀ y, ¬ ∀ᵐ ω ∂coin, f 0 ω y ≤ y) ∧
      ∀ t, level f (fun _ => 0) t false ≤ x := by
  intro f
  have hm : Measurable (f 0) := measurable_of_finite _
  refine ⟨fun t => IdentDistrib.refl hm.aemeasurable, fun y h => ?_, fun t => ?_⟩
  · have h1 : coin {true} ≠ 0 := by
      rw [coin_apply _ (measurableSet_singleton _)]; simp
    refine h1 (measure_mono_null (fun ω hω => ?_) (ae_iff.1 h))
    rw [Set.mem_singleton_iff] at hω
    subst hω
    simp only [f, Set.mem_ofPred_eq, not_le, ite_true]
    calc y ≤ 2 * y := le_mul_of_one_le_left zero_le one_le_two
      _ < 2 * y + b := lt_add_of_pos_right _ hb
  · refine le_trans ?_ hx
    induction t with
    | zero => exact zero_le
    | succ t ih =>
      calc level f (fun _ => 0) (t + 1) false = 2⁻¹ * level f (fun _ => 0) t false + b := by simp [level, f]
        _ ≤ 2⁻¹ * (2 * b) + b := add_le_add (mul_le_mul_right ih _) le_rfl
        _ = 2 * b := by rw [inv_mul_cancel_left₀ two_ne_zero, two_mul]

/-- **The bound on growth is needed (control for Proposition 11.25(c)).** A level that doubles in every round, from `1`
and with nothing added, reaches `4` in two rounds, while the bound without its premise would be below one at every
power `κ > 0`. -/
theorem moment_needed : ∃ X : ℕ → ℝ, X 0 = 1 ∧ (∀ t, 0 ≤ X t) ∧ (∀ t, X (t + 1) ≤ 2 * X t + 0) ∧ 4 ≤ X 2 ∧
    ∀ κ : ℝ, 0 < κ → ((1 : ℝ) ^ κ + 0) / 4 ^ κ < 1 := by
  exact ⟨fun t => 2 ^ t, by norm_num, fun t => by positivity, fun t => by
    show (2 : ℝ) ^ (t + 1) ≤ 2 * 2 ^ t + 0; rw [pow_succ]; linarith, by norm_num, fun κ hκ => by
    rw [Real.one_rpow, add_zero, div_lt_one (by positivity)]; exact Real.one_lt_rpow (by norm_num) hκ⟩

/-- **A power above one will not do (control for Proposition 11.25(c)).** A level that adds `1` in each of two rounds
reaches `2` for certain, while at `κ = 2` the bound would be `1/2`. -/
theorem power_at_most_one_needed : ∃ X : ℕ → ℝ, X 0 = 0 ∧ (∀ t, 0 ≤ X t) ∧
    (∀ t, X (t + 1) ≤ 1 * X t + if t < 2 then 1 else 0) ∧ 2 ≤ X 2 ∧
      ((0 : ℝ) ^ (2 : ℝ) + ∑ _t ∈ range 2, (1 : ℝ) ^ (2 : ℝ)) / 2 ^ (2 : ℝ) = 1 / 2 := by
  refine ⟨fun t => min t 2, by simp, fun t => by positivity, fun t => ?_, by norm_num, by norm_num [sum_range_succ]⟩
  show min ((t + 1 : ℕ) : ℝ) 2 ≤ 1 * min (t : ℝ) 2 + _
  by_cases h : t < 2
  · rw [ite_eq_left h, one_mul]; push_cast
    calc min ((t : ℝ) + 1) 2 ≤ min ((t : ℝ) + 1) (2 + 1) := min_le_min le_rfl (by norm_num)
      _ = min (t : ℝ) 2 + 1 := min_add_add_right _ _ _
  · rw [ite_eq_right h, one_mul, add_zero]
    have : (2 : ℝ) ≤ t := by exact_mod_cast not_lt.1 h
    rw [min_eq_right this]; exact min_le_right _ _

/-- **The bound is attained (control for Proposition 11.25(c)).** From the level `1`, one fair round doubles or ends
it. It does not grow on average, and it reaches `2` with chance exactly `1/2`, the bound at `κ = 1`. -/
theorem crossing_bound_attained :
    let X : ℕ → Bool → ℝ := fun t ω => if t = 0 then 1 else if ω then 2 else 0
    let M : Bool → ℝ := fun ω => if ω then 2 else 0
    ∫ ω, M ω ∂coin = 1 ∧ (∀ ω, X 1 ω = M ω * X 0 ω + 0) ∧ (∀ t ω, X (t + 2) ω = 1 * X (t + 1) ω + 0) ∧
      coin {ω | ∃ t, 2 ≤ X t ω} = ENNReal.ofReal (1 / 2) := by
  intro X M
  have := coin_prob
  refine ⟨?_, fun ω => by simp [X, M], fun t ω => by simp [X], ?_⟩
  · rw [coin, integral_smul_measure, integral_add_measure (.of_finite) (.of_finite)]
    simp [M]
  · have h1 : {ω | ∃ t, 2 ≤ X t ω} = {true} := by
      ext ω
      cases ω
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, reduceCtorEq, iff_false, not_exists, not_le]
        intro t
        by_cases h : t = 0 <;> simp [X, h]
      · simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, iff_true]
        exact ⟨1, by simp [X]⟩
    rw [h1, coin_apply _ (measurableSet_singleton _)]
    simp [ENNReal.ofReal_inv_of_pos]

/-- **Rounds that open with a failed certificate are not counted (control for Proposition 11.15(d)).** Where the
certificates hold in no round, the number counted is `0`, whatever the allotments, while the number of injuries in `T`
rounds is `T n` for any number `n` a round. -/
theorem failed_certificates_uncounted (n : ℝ) (T : ℕ) :
    (∑ _t ∈ range T, (∅ : Set Unit).indicator (fun _ => n) () = 0) ∧ ∑ _t ∈ range T, n = T * n := by
  simp

end Veil.GrowingLevelControls
