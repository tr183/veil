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
ratio error is attained; the condition for the advice to stay least must cover ties; greedy's residual has no finite
ratio; whether a better pass chance and one more seat are substitutes or complements turns on the pass chance, and
one end of the change does not set it; a rotation of two configurations over rounds beats every fixed
configuration within the same average budget; and optimistic certification needs every certificate at least its
planned value.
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
(`1` each), so the first may be advised; at true bounds `K` and `1`, its regret is `K = K̄/K̲` with `K̲ = 1`, `K̄ = K`. -/
theorem ratio_attained {K : ℝ} (hK : 1 ≤ K) :
    ((1 : ℝ) ≤ 1) ∧ K * 1 = K * (1 : ℝ) ∧ K / 1 = K ∧ (1 : ℝ) ≤ K := by
  refine ⟨le_rfl, rfl, div_one K, hK⟩

/-- **The condition must cover ties (Proposition 10.30(b)).** A and B are both estimated at `1/10`, each off by a
factor `2`; C is estimated and true at `1` with factor `1`. The condition against C holds (`2 * 1 * (1/10) ≤ 1`), and
A's and B's true values `1/5` and `1/20` are within their factors, yet B is below A. -/
theorem stays_least_needs_ties :
    (2 : ℚ) * 1 * (1 / 10) ≤ 1 ∧ (1 / 5 : ℚ) ≤ 2 * (1 / 10) ∧ (1 / 10 : ℚ) ≤ 2 * (1 / 20) ∧ (1 / 20 : ℚ) < 1 / 5 := by
  norm_num

/-- **Greedy's residual has no finite ratio (Proposition 10.29(c)).** One term at `1`; A costs `1` and certifies
`1/2 - gap`, any value below `1/2`; B costs `2` and certifies `0`; the budget is `2`. A removes more per unit of cost
than B, the budget left after A does not pay for B, and greedy ends at `1/2 - gap > 0` where B alone gives `0`. -/
theorem greedy_residual_unbounded {gap : ℝ} (hgap : 0 < gap) (hgap' : gap < 1 / 2) :
    (1 - (1 / 2 - gap)) / 1 > (1 - 0) / 2 ∧ (1 : ℝ) + 2 > 2 ∧ (0 : ℝ) < 1 / 2 - gap := by
  refine ⟨by linarith, by norm_num, by linarith⟩

/-- **Seats and the pass chance: the sign turns on the pass chance (Proposition 10.29(a)).** With one seat (`k = 1`),
`g ρ = ρ (1 - ρ)` rises from `ρ' = 1/20` to `ρ = 1/10` (substitutes) and falls from `ρ' = 4/5` to `ρ = 9/10`
(complements). -/
theorem seat_pass_sign_turns :
    (1 / 20 : ℚ) * (1 - 1 / 20) < (1 / 10) * (1 - 1 / 10) ∧ (9 / 10 : ℚ) * (1 - 9 / 10) < (4 / 5) * (1 - 4 / 5) := by
  norm_num

/-- **Across the turn, one end does not set the sign (Proposition 10.29(a)).** With one seat (`k = 1`), from
`ρ' = 1/100` to `ρ = 9/10`, `g` rises: substitutes, though `ρ` is above `1/2`. -/
theorem seat_pass_across_turn :
    (1 / 100 : ℚ) * (1 - 1 / 100) < (9 / 10) * (1 - 9 / 10) ∧ (1 / 2 : ℚ) < 9 / 10 := by
  norm_num

/-- **Rotation beats every fixed configuration (Proposition 10.28(c)).** Two configurations, of cost `0` and bound
`1`, and of cost `3` and bound `1/10`; an average budget of `2`. The only fixed configuration within it has bound `1`;
rotating, one round in three at the first and two at the second, averages a cost of `2` and a bound of `2/5`. -/
theorem rotation_beats_fixed :
    ((1 : ℚ) / 3 * 0 + 2 / 3 * 3 = 2) ∧ ((1 : ℚ) / 3 * 1 + 2 / 3 * (1 / 10) = 2 / 5) ∧ ((2 : ℚ) / 5 < 1) ∧
      ¬ ((3 : ℚ) ≤ 2) := by
  norm_num

/-- **The stopping rule needs every certificate at least its planned value (Proposition 10.31(a)).** A rule that
reports `3/5` on the clean record of `13` draws, `1/5` on six blind draws then seven clear, and `1` otherwise fails
with chance below `1/6000` at every rate: its two exceptional records have chances at most `(6/13)^6 (7/13)^7` and
`(2/5)^13` where they fail. A measured configuration at `2/5` is least on planned values, against one planned at
`3/5`, yet the second can certify `1/5`. This control checks the numbers; that `x^6 (1 − x)^7` is at most
`(6/13)^6 (7/13)^7` on `[0, 1]` is calculus, not stated here. -/
theorem optimistic_stop_needs_hle :
    ((6 : ℚ) / 13) ^ 6 * (7 / 13) ^ 7 + (2 / 5) ^ 13 < 1 / 6000 ∧ (2 / 5 : ℚ) < 3 / 5 ∧ (1 / 5 : ℚ) < 2 / 5 := by
  norm_num

end Veil.AdvisePropsControls
