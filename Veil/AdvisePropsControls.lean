/-
veil: release 52, negative controls for `Veil.AdviseProps` (Section 10). PROOFS, 10 December 2026.
The statements are those of statements/AdvisePropsControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Advise

/-!
# Veil.AdvisePropsControls: negative controls for `Veil.AdviseProps`

Each control checks the arithmetic of an example in Propositions 10.27 to 10.31: two safeguards that are complements
defeat a greedy choice (two doors); substitutes are not nested even at budgets a price supports; the factor of a
ratio error is attained; greedy's residual has no finite ratio; whether a better pass chance and one more seat are
substitutes or complements turns on the pass chance; and a rotation of two configurations over rounds beats every
fixed configuration within the same average budget.
-/

open Veil.Advise

namespace Veil.AdvisePropsControls

/-- **Two doors (Proposition 10.29(c)).** With the route `x ⊕ y`, either safeguard alone removes nothing, and both
remove all. -/
theorem two_doors : oplus 1 0 = 1 ∧ oplus 0 1 = 1 ∧ oplus 0 0 = 0 ∧ oplus 1 1 = 1 := by
  unfold oplus; norm_num

/-- (helper) The bound plus `υ` times the cost in the control `substitutes_not_nested`: one term at `1`; A (`a`)
costs `1` and certifies `1/2`, B (`b`) costs `2` and certifies `1/10`, and the term takes the best certificate
installed. -/
def substG (υ : ℚ) (a b : Bool) : ℚ :=
  (if b then 1 / 10 else if a then 1 / 2 else 1) + υ * ((if a then 1 else 0) + (if b then 2 else 0))

/-- **Substitutes are not nested, even at budgets a price supports (Proposition 10.29(b)).** At the price `9/20`, A
alone is the unique least of bound plus price times cost; at the lower price `3/10` it is B alone, which does not
contain A. -/
theorem substitutes_not_nested :
    (∀ a b, (a, b) ≠ (true, false) → substG (9 / 20) true false < substG (9 / 20) a b) ∧
      (∀ a b, (a, b) ≠ (false, true) → substG (3 / 10) false true < substG (3 / 10) a b) := by
  refine ⟨?_, ?_⟩ <;> intro a b h <;> cases a <;> cases b <;> simp_all [substG] <;> norm_num

/-- **The factor of a ratio error is attained (Proposition 10.27(c)).** Two configurations tie at the bounds entered
(`1` each), so the first may be advised; at true bounds `K` and `1`, its regret is `K = r̄/r̲` with `r̲ = 1`, `r̄ = K`. -/
theorem ratio_attained {K : ℝ} (hK : 1 ≤ K) :
    ((1 : ℝ) ≤ 1) ∧ K * 1 = K * (1 : ℝ) ∧ K / 1 = K ∧ (1 : ℝ) ≤ K := by
  refine ⟨le_rfl, rfl, div_one K, hK⟩

/-- **Greedy's residual has no finite ratio (Proposition 10.29(c)).** One term at `1`; A costs `1` and certifies
`1/2 - Ξ`, B costs `2` and certifies `0`; the budget is `2`. A removes more per unit of cost than B, the budget left
after A does not pay for B, and greedy ends at `1/2 - Ξ > 0` where B alone gives `0`. -/
theorem greedy_residual_unbounded {Ξ : ℝ} (hΞ : 0 < Ξ) (hΞ' : Ξ < 1 / 2) :
    (1 - (1 / 2 - Ξ)) / 1 > (1 - 0) / 2 ∧ (1 : ℝ) + 2 > 2 ∧ (0 : ℝ) < 1 / 2 - Ξ := by
  refine ⟨by linarith, by norm_num, by linarith⟩

/-- **Seats and the pass chance: the sign turns on the pass chance (Proposition 10.29(a)).** With one seat (`k = 1`),
`g ρ = ρ (1 - ρ)` rises from `ρ' = 1/20` to `ρ = 1/10` (substitutes) and falls from `ρ' = 4/5` to `ρ = 9/10`
(complements). -/
theorem seat_pass_sign_turns :
    (1 / 20 : ℚ) * (1 - 1 / 20) < (1 / 10) * (1 - 1 / 10) ∧ (9 / 10 : ℚ) * (1 - 9 / 10) < (4 / 5) * (1 - 4 / 5) := by
  norm_num

/-- **Rotation beats every fixed configuration (Proposition 10.28(c)).** Two configurations, of cost `0` and bound
`1`, and of cost `3` and bound `1/10`; an average budget of `2`. The only fixed configuration within it has bound `1`;
rotating, one round in three at the first and two at the second, averages a cost of `2` and a bound of `2/5`. -/
theorem rotation_beats_fixed :
    ((1 : ℚ) / 3 * 0 + 2 / 3 * 3 = 2) ∧ ((1 : ℚ) / 3 * 1 + 2 / 3 * (1 / 10) = 2 / 5) ∧ ((2 : ℚ) / 5 < 1) ∧
      ¬ ((3 : ℚ) ≤ 2) := by
  norm_num

end Veil.AdvisePropsControls
