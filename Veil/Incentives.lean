/-
veil: what counts toward the hard constraint (V8). PROOFS, 4 December 2026.
The statements are those of statements/Incentives_Statements.lean, word for word.
The hard constraint is a worst case over a class of adversary types. An incentive (a stake, a deposit as a
deterrent, a sanction) changes the harm a type chooses to do from `f τ` to `g τ`; a type whose choice ignores the
incentive has `g τ = f τ`. In the per-round program with every party at the common cap, the work served is
`n·a/(G + U)`: `a ≥ 0` the round's allotment, `G = γ ῑ m > 0` the certified deliberate hazard per unit of cap,
`U ≥ 0` the non-deliberate hazard per unit of cap summed over the `n` parties. An incentive cannot lower `G`; this file
does not connect `G` to the worst case over types, and the two halves (the worst case; the work at the cap) are
independent.
-/
import Mathlib

namespace Veil

/-- **V8, the worst case is not lowered.** If the class `T` of adversary types contains a type `τ₀` that ignores the
incentive and does the most harm without it, then the worst case over `T` with the incentive is at least the worst
case without it. -/
theorem worst_case_not_lowered {τ : Type*} (T : Finset τ) (f g : τ → ℝ) (τ₀ : τ) (h₀ : τ₀ ∈ T)
    (hign : g τ₀ = f τ₀) (hmax : ∀ t ∈ T, f t ≤ f τ₀) :
    T.sup' ⟨τ₀, h₀⟩ f ≤ T.sup' ⟨τ₀, h₀⟩ g := by
  have h1 : T.sup' ⟨τ₀, h₀⟩ f = f τ₀ :=
    le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' f h₀)
  rw [h1, ← hign]
  exact Finset.le_sup' g h₀

/-- **V8, the deliberate term bounds the work.** Whatever an incentive does to `U ≥ 0`, the work served at the
common cap, `n a/(G + U)`, is at most `n a/G` (`n, a ≥ 0`, `G > 0`). -/
theorem work_le_deliberate (n a G U : ℝ) (hn : 0 ≤ n) (ha : 0 ≤ a) (hG : 0 < G) (hU : 0 ≤ U) :
    n * a / (G + U) ≤ n * a / G := by
  have hna : 0 ≤ n * a := mul_nonneg hn ha
  exact div_le_div_of_nonneg_left hna hG (by linarith)

/-- **V8, what lowering the non-deliberate hazard buys.** Lowering it from `U` to `U'`, `0 ≤ U' ≤ U`, changes the
work by `n a (U − U')/((G + U')(G + U))` (a gain when `n, a ≥ 0`): the allotment freed at the old cap, `(a/(G + U))(U − U')`, times the work
an allotment buys at the new hazard, `n/(G + U')`. -/
theorem work_gain_eq (n a G U U' : ℝ) (hG : 0 < G) (hU' : 0 ≤ U') (hUU : U' ≤ U) :
    n * a / (G + U') - n * a / (G + U) = n / (G + U') * (a / (G + U) * (U - U')) := by
  have h1 : G + U' ≠ 0 := by positivity
  have h2 : G + U ≠ 0 := (by linarith : (0:ℝ) < G + U).ne'
  field_simp
  ring

/-- **V8, and at most this.** The gain is at most `(n/G)·(a/(G + U))·(U − U')` (`n, a ≥ 0`). -/
theorem work_gain_le (n a G U U' : ℝ) (hn : 0 ≤ n) (ha : 0 ≤ a) (hG : 0 < G) (hU' : 0 ≤ U') (hUU : U' ≤ U) :
    n * a / (G + U') - n * a / (G + U) ≤ n / G * (a / (G + U) * (U - U')) := by
  rw [work_gain_eq n a G U U' hG hU' hUU]
  have hX : 0 ≤ a / (G + U) * (U - U') :=
    mul_nonneg (div_nonneg ha (by linarith)) (by linarith)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hn hG (by linarith)) hX

end Veil
