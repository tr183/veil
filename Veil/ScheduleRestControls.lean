/-
veil: release 57, controls for Veil.ScheduleRest. PROOFS, 23 December 2026.
The statements are those of statements/ScheduleRestControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.ScheduleRest

/-!
# Veil.ScheduleRestControls: what fails without each premise, and worked numbers

For Proposition 10.28: a price can miss the best configuration at a budget (`price_misses_best`); a price on time can
support fewer configurations than a price on the bound (`time_price_supports_fewer`); a schedule that forgets the cost
of its switch overspends (`switch_overspends`). For Proposition 5.9: a corner is not best for values that are not
convex (`corner_needs_convex`); the equal-marginal split of growing charges can lose a whole round
(`marginals_lose_whole_round`); the rule on the hulls can lose (`hull_rule_can_lose`); an allotment chosen on
information that the certificate does not condition on is not covered (`own_information_needed`); a ledger that gives
what it does not have breaks the joint spend (`unspent_needed`); and the numbers of the example of (e)
(`worked_private`). -/

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace Veil.ScheduleRestControls

open Veil.ScheduleRest

/-- **A price can miss the best at a budget (Proposition 10.28(b)).** Three configurations cost `0`, `1`, `2`, with the
bounds `2`, `3/2`, `0`. Within the budget `1` the second is best, and no price `υ ≥ 0` supports it. -/
theorem price_misses_best :
    let c : Fin 3 → ℝ := ![0, 1, 2]
    let Φ : Fin 3 → ℝ := ![2, 3 / 2, 0]
    (∀ σ, c σ ≤ 1 → Φ 1 ≤ Φ σ) ∧ ∀ υ, 0 ≤ υ → ¬Supported univ c Φ υ 1 := by
  intro c Φ
  refine ⟨fun σ hσ => ?_, fun υ _ h => ?_⟩
  · fin_cases σ
    · simp [Φ]; norm_num
    · exact le_rfl
    · simp [c] at hσ
  · have h0 := h.2 0 (mem_univ _)
    have h2 := h.2 2 (mem_univ _)
    simp [c, Φ] at h0 h2
    linarith

/-- **A price on time can support fewer (Proposition 10.28(d)).** Three configurations cost `0`, `1`, `2`, with the
bounds `3`, `2`, `1` on one straight piece; the allowance is `6` and nothing else is charged. The price `1` on the
bound supports all three. No price on time supports the middle one: the rounds are `2`, `3`, and `6`. -/
theorem time_price_supports_fewer :
    let c : Fin 3 → ℝ := ![0, 1, 2]
    let Φ : Fin 3 → ℝ := ![3, 2, 1]
    (∀ σ, Supported univ c Φ 1 σ) ∧ ∀ υ' : ℝ, ¬∀ ρ, 6 / Φ ρ - υ' * c ρ ≤ 6 / Φ 1 - υ' * c 1 := by
  intro c Φ
  refine ⟨fun σ => ⟨mem_univ _, fun ρ _ => ?_⟩, fun υ' h => ?_⟩
  · fin_cases σ <;> fin_cases ρ <;> simp [c, Φ] <;> norm_num
  · have h0 := h 0
    have h2 := h 2
    simp [c, Φ] at h0 h2
    linarith

/-- **A switch must be counted (Proposition 10.28(c)).** Two configurations cost `0` and `2`, a switch costs `1`, and
the budget is `1` a round for two rounds. Run one round each, they average the budget, and with the switch they spend
`3`, more than `2`. -/
theorem switch_overspends :
    let c : Bool → ℝ := fun b => if b then 2 else 0
    let s : ℕ → Bool := fun t => if t < 1 then false else true
    ∑ t ∈ range 2, c (s t) = 2 * 1 ∧ ∑ t ∈ range 2, c (s t) + 1 * switches 2 s = 3 := by
  intro c s
  have h1 : ∑ t ∈ range 2, c (s t) = 2 := by simp [sum_range_succ, c, s]
  have h2 : switches 2 s = 1 := by simp [switches, s]
  rw [h1, h2]; norm_num

/-- **A corner needs convex values (Proposition 5.9(c)).** Two subsystems each have the value `min(L, 1)`, concave and
not convex. Of the allowance `2`, equal shares are worth `2`, and a corner is worth `1`. -/
theorem corner_needs_convex :
    let V : ℝ → ℝ := fun L => min L 1
    V 0 = 0 ∧ 0 ≤ V 2 ∧ V 1 + V 1 = 2 ∧ V 2 + V 0 = 1 := by
  norm_num

/-- **The equal-marginal split of growing charges can lose a whole round (Proposition 5.9(c)).** Two subsystems charge
`1, 2, 4, …` and `2, 4, 8, …`, and `L₀ = 3`. The split `(2, 1)` has equal marginal rounds and buys the most rounds in
real numbers. In whole rounds it buys one in the first and none in the second, where `(1, 2)` buys one in each. -/
theorem marginals_lose_whole_round :
    ((2 - 1 : ℝ) / ((1 + (2 - 1) * 2) * Real.log 2) = (2 - 1) / ((2 + (2 - 1) * 1) * Real.log 2)) ∧
      (∀ L : Bool → ℝ, (∀ i, 0 ≤ L i) → L false + L true ≤ 3 →
        lifetime 1 2 (L false) + lifetime 2 2 (L true) ≤ lifetime 1 2 2 + lifetime 2 2 1) ∧
      ((∑ t ∈ range 1, (1 : ℝ) * 2 ^ t ≤ 2 ∧ ¬∑ t ∈ range 2, (1 : ℝ) * 2 ^ t ≤ 2) ∧
        ¬∑ t ∈ range 1, (2 : ℝ) * 2 ^ t ≤ 1) ∧
      ∑ t ∈ range 1, (1 : ℝ) * 2 ^ t ≤ 1 ∧ ∑ t ∈ range 1, (2 : ℝ) * 2 ^ t ≤ 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by norm_num, fun L hL hLs => ?_, by norm_num [sum_range_succ], by norm_num, by norm_num⟩
  have h := growing_split (κ := Bool) univ (C := fun i => if i then 2 else 1) (ζ := fun _ => 2)
    (Lstar := fun i => if i then 1 else 2) (L₀ := 3) (Λ := 1 / (3 * Real.log 2)) (by positivity)
    (fun i _ => by cases i <;> norm_num) (fun _ _ => by norm_num) (fun i _ => by cases i <;> norm_num)
    (by simp; norm_num) (fun i _ _ => by cases i <;> norm_num) (fun i _ h => by cases i <;> norm_num at h) L
    (fun i _ => hL i) (by simp; linarith)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h
  linarith

/-- **The rule on the hulls can lose (Proposition 5.9(d)).** One subsystem's options take `0`, `1`, `2` of the
allowance and are worth `0`, `9/10`, `2`. The middle one lies below the concave hull, whose vertices are at `0` and
`2`. Of the allowance `1` the rule takes the lower vertex, worth `0`; the best option is worth `9/10`, within the rise
`2` between the vertices. -/
theorem hull_rule_can_lose :
    let c : Fin 3 → ℝ := ![0, 1, 2]
    let v : Fin 3 → ℝ := ![0, 9 / 10, 2]
    (∀ υ, 0 ≤ υ → ¬Supported univ c (fun σ => -v σ) υ 1) ∧ (∀ σ, c σ ≤ 1 → v σ ≤ v 1) ∧ v 0 < v 1 ∧
      v 1 ≤ v 0 + (v 2 - v 0) := by
  intro c v
  refine ⟨fun υ _ h => ?_, fun σ hσ => ?_, by simp [v], by simp [v]; norm_num⟩
  · have h0 := h.2 0 (mem_univ _)
    have h2 := h.2 2 (mem_univ _)
    simp [c, v] at h0 h2
    linarith
  · fin_cases σ
    · simp [v]; norm_num
    · exact le_rfl
    · simp [c] at hσ

/-- **An allotment must be chosen on the certificate's own information (Proposition 5.9(e)).** Two states, each with
chance `1/2`, and a certificate that conditions on nothing. The harm at the allotment `x` comes in the state `true`
when `x ≥ 1/2`: at every allotment fixed in advance its chance is at most `x`. An allotment that reads the state,
`1/2` in the state `true` and `0` in the other, has the mean `1/4`, and the harm has chance `1/2`. -/
theorem own_information_needed :
    ∃ μ : Measure Bool, IsProbabilityMeasure μ ∧ ∃ H : ℝ≥0 → Set Bool, Monotone H ∧
      (∀ x A, MeasurableSet[⊥] A → μ (A ∩ (H x ∩ Set.univ)) ≤ x * μ A) ∧
        ∃ a : Bool → ℝ≥0, ∫⁻ ω, a ω ∂μ = 1 / 4 ∧ μ {ω | ω ∈ H (a ω)} = 1 / 2 := by
  set μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false with hμ
  have hval : ∀ A : Set Bool, μ A = 1 / 2 * A.indicator 1 true + 1 / 2 * A.indicator 1 false := fun A => by
    simp [hμ]
  have huniv : μ Set.univ = 1 := by rw [hval]; simp [ENNReal.inv_two_add_inv_two]
  refine ⟨μ, ⟨huniv⟩, fun x => {ω | ω = true ∧ 1 / 2 ≤ x}, fun x y h ω hω => ⟨hω.1, hω.2.trans h⟩, fun x A hA => ?_,
    fun ω => if ω then 1 / 2 else 0, ?_, ?_⟩
  · rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
    · simp
    · rw [huniv, mul_one, Set.univ_inter, Set.inter_univ, hval]
      by_cases hx : 1 / 2 ≤ x
      · have h1 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≤ x := by exact_mod_cast hx
        have h2 : {ω : Bool | ω = true ∧ 1 / 2 ≤ x} = {true} := by
          ext ω; exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
        change 1 / 2 * {ω : Bool | ω = true ∧ 1 / 2 ≤ x}.indicator 1 true +
          1 / 2 * {ω : Bool | ω = true ∧ 1 / 2 ≤ x}.indicator 1 false ≤ (x : ℝ≥0∞)
        rw [h2]
        refine le_trans (le_of_eq ?_) h1
        rw [ENNReal.coe_div (by norm_num)]
        simp
      · have h2 : {ω : Bool | ω = true ∧ 1 / 2 ≤ x} = ∅ :=
          Set.eq_empty_of_forall_notMem fun ω h => hx h.2
        change 1 / 2 * {ω : Bool | ω = true ∧ 1 / 2 ≤ x}.indicator 1 true +
          1 / 2 * {ω : Bool | ω = true ∧ 1 / 2 ≤ x}.indicator 1 false ≤ (x : ℝ≥0∞)
        rw [h2]; simp
  · rw [hμ, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    simp only [ite_true, Bool.false_eq_true, ite_false, ENNReal.coe_zero, smul_eq_mul]
    rw [ENNReal.coe_div (by norm_num), ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    simp; norm_num
  · rw [hval]; simp [Set.indicator]

/-- **A ledger must give from its unspent balance (Proposition 5.9(e)).** Two ledgers start with nothing. In round `0`
the first gives `1` that it does not have, and the second spends it: the allotments add up to `1`, more than the `0`
that the ledgers were given. -/
theorem unspent_needed :
    let L : Bool → ℝ≥0 := fun _ => 0
    let mv : Bool → Bool → ℕ → Unit → ℝ≥0 := fun i j _ _ => if i = false ∧ j = true then 1 else 0
    let rule : Bool → ℕ → ℝ≥0 → Unit → ℝ≥0 := fun _ _ x _ => x
    ∑ i, ∑ t ∈ range 1, allotment univ L mv rule i t () = 1 ∧ ∑ i, L i = 0 := by
  intro L mv rule
  simp [allotment, held, balance, L, mv, rule]
  decide

/-- **The numbers of the example of Proposition 5.9(e).** For `L ≤ p` the chance of a harm is the charge `L` times `(1
− (1 − p)^T)/p`. At `p = 1/100` and `T = 100` that is between `63` and `64` times the charge; at `p = 1/2`, `T = 2`,
and `L = 1/4` the chance is `3/8`. -/
theorem worked_private :
    (∀ (T : ℕ) (p L : ℝ), 0 < p → L ≤ p → (1 - (1 - p) ^ T) * min 1 (L / p) = (1 - (1 - p) ^ T) / p * L) ∧
      (63 : ℝ) < (1 - (1 - 1 / 100) ^ 100) / (1 / 100) ∧ (1 - (1 - 1 / 100) ^ 100) / (1 / 100) < (64 : ℝ) ∧
      (1 - (1 - 1 / 2) ^ 2) * min 1 (1 / 4 / (1 / 2)) = (3 / 8 : ℝ) := by
  refine ⟨fun T p L hp h => ?_, by norm_num, by norm_num, ?_⟩
  · rw [min_eq_right ((div_le_one hp).mpr h)]; ring
  · rw [min_eq_right (by norm_num)]; norm_num

end Veil.ScheduleRestControls
