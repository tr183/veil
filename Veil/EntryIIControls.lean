/-
veil: negative controls for `Veil.EntryII`. PROOFS, 5 December 2026.
The statements are those of statements/EntryIIControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The proofs are checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.EntryII

open scoped BigOperators

namespace Veil.EntryIIControls

open Veil.EntryII

/-- **Control for `hidden_le`: the rate must hold in every round.** If the evidence cannot surface in the first round
(`p 0 = 0`, the premise fails there), it is still hidden after one round with chance `1`, above `(1 − 1/2)^1`. -/
theorem hidden_needs_every_round :
    ¬ (1 - ∑ i ∈ Finset.range 1, (fun _ : ℕ => (0 : ℝ)) i ≤ (1 - 1 / 2) ^ 1) := by
  norm_num

/-- **Control for `found_while_locked`: the attempt must precede the exit.** An attempt made after its party left has
fewer rounds before the lock ends (`k = 0 < T = 1`); with `p₀ = 0` and `μ = 1/2` and evidence that surfaces only from
round `1`, it is found while locked with chance `0`, below `p₀ + (1 − p₀)(1 − (1 − μ)^T) = 1/2`. -/
theorem found_needs_window :
    ∑ i ∈ Finset.range (0 + 1), (fun t : ℕ => if t = 0 then (0 : ℝ) else 1 / 2) i <
      0 + (1 - 0) * (1 - (1 - (1 / 2 : ℝ)) ^ 1) := by
  norm_num

/-- **Control for `kept_draw_chance`: removing held seats raises the draw chance.** Four seats, one adversarial, two
honest seats taken out: one draw meets the adversary with chance `1/2`, above the bound `1/(4 − 1 + 1) = 1/4` that
holds when holds leave seats in place. -/
theorem removed_seats_raise :
    (1 : ℝ) / ((4 - 1 + 1 : ℕ) : ℝ) < drawChance ((Finset.range 4 \ {1, 2}) \ ∅) {0} := by
  have h : (Finset.range 4 \ {1, 2}) \ ∅ = {0, 3} := by decide
  rw [h]
  simp [drawChance]
  norm_num

/-- **Control for `frequent_charge`: the premise `r ≥ 1` is needed.** At `r = 1/2` and `x = 1/2` the exact count is not
divided by `r`: `−ln(1 − r x) < r·(−ln(1 − x))`, that is `r·ln(1 − x) < ln(1 − r x)`. -/
theorem frequent_needs_r_ge_one :
    (1 / 2 : ℝ) * Real.log (1 - 1 / 2) < Real.log (1 - 1 / 2 * (1 / 2)) := by
  have e : (2 : ℝ) * Real.log (1 - 1 / 2 * (1 / 2)) = Real.log (9 / 16) := by
    rw [← Real.log_rpow (by norm_num)]
    norm_num
  have h : Real.log (1 - 1 / 2) < Real.log (9 / 16) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- **Control for `richer_fronts`: twice the capital can field more than twice the fronts.** At the deposit
`17/100` of the capital, just above a sixth, the adversary fields `5` fronts, and `11`, not `10`, with twice the
capital. -/
theorem richer_not_exact :
    ⌊(1 : ℝ) / (17 / 100)⌋₊ = 5 ∧ ⌊(2 : ℝ) * 1 / (17 / 100)⌋₊ = 11 := by
  constructor
  · rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  · rw [Nat.floor_eq_iff (by norm_num)]; norm_num

/-- **Control for `clean_record_bound`: the procedure must not look ahead.** With two trials, `x = 1/2` and `δ = 1/4`,
the rule that has certified by trial `1` exactly when the whole record is clean (it reads the second outcome early) is
nonnegative, never withdraws and is valid, yet `(1 − x)^1 · cert 1 0 = 1/2 > 1/4`. -/
theorem clean_record_needs_adapted :
    ∃ cert : ℕ → (Fin 2 → Bool) → ℝ, (∀ m h, 0 ≤ cert m h) ∧ (∀ h, cert 1 h ≤ cert 2 h) ∧
      (∑ h, recordLaw 2 (1 / 2) h * cert 2 h ≤ 1 / 4) ∧ (1 / 4 : ℝ) < (1 - 1 / 2) ^ 1 * cert 1 (fun _ => false) := by
  refine ⟨fun _ h => if h = (fun _ => false) then 1 else 0, fun m h => by dsimp only; split_ifs <;> norm_num,
    fun h => le_rfl, ?_, by norm_num⟩
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [recordLaw, Fin.prod_univ_two]
  norm_num

end Veil.EntryIIControls
