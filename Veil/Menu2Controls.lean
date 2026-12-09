/-
veil: negative controls for `Veil.Menu2`. PROOFS, 5 December 2026.
The statements are those of statements/Menu2Controls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Menu2

open scoped BigOperators

namespace Veil.Menu2Controls

open Finset Veil.Menu2

/-- `escape_anti_k` needs `ρ ≤ 1`: at `s = 0`, `ρ = 2`, one authorizer more raises the "escape chance" from `1` to
`2`. -/
theorem escape_anti_k_needs_le_one :
    ¬ ∀ (s ρ : ℝ) (k k' : ℕ), s ≤ 1 → 0 ≤ ρ → k ≤ k' → escape s ρ k' ≤ escape s ρ k := by
  intro H
  have := H 0 2 0 1 (by norm_num) (by norm_num) (by norm_num)
  unfold escape at this
  norm_num at this

/-- `safeguard_F14_term_end` needs a limit on the fall within the term: with rates `1` then `0` over a term of two
rounds, the end of the term certifies `0` and the first round's rate is `1`. -/
theorem safeguard_F14_needs_fall_limit :
    ¬ ∀ (w : ℕ → ℝ) (U : ℝ) (T : ℕ), 0 < T → w (T - 1) ≤ U → ∀ t, t < T → w t ≤ U := by
  intro H
  have := H (fun t => if t = 0 then 1 else 0) 0 2 (by norm_num) (by norm_num) 0 (by norm_num)
  norm_num at this

/-- (bridge) The name of `safeguard_F14_needs_fall_limit` through release 48 (safeguard F14, row 114 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_114_needs_fall_limit :
    ¬ ∀ (w : ℕ → ℝ) (U : ℝ) (T : ℕ), 0 < T → w (T - 1) ≤ U → ∀ t, t < T → w t ≤ U := by
  exact safeguard_F14_needs_fall_limit

/-- `safeguard_F30_reversals`: the share reversed is not itself a bound on the share wrongful. If all findings are
wrongful and the second decision reverses half of them and none that are sound, the share reversed is `1/2` and the
share wrongful `1`. -/
theorem safeguard_F30_reversed_share_not_bound :
    ¬ ∀ (w ρw ρr o : ℝ), 0 ≤ w → w ≤ 1 → 0 ≤ ρr → 0 < ρw → o = w * ρw + (1 - w) * ρr → w ≤ o := by
  intro H
  have := H 1 (1 / 2) 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- (bridge) The name of `safeguard_F30_reversed_share_not_bound` through release 48 (safeguard F30, row 256 of the
supplement's Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_256_reversed_share_not_bound :
    ¬ ∀ (w ρw ρr o : ℝ), 0 ≤ w → w ≤ 1 → 0 ≤ ρr → 0 < ρw → o = w * ρw + (1 - w) * ρr → w ≤ o := by
  exact safeguard_F30_reversed_share_not_bound

/-- `safeguard_C26_contested` needs the contested plants to be passed together at least as often: if they are passed
less often, keeping them lowers the measured chance. -/
theorem safeguard_C26_needs_order :
    ¬ ∀ (x πc πu : ℝ), 0 ≤ x → πu ≤ x * πc + (1 - x) * πu := by
  intro H
  have := H 1 0 1 (by norm_num)
  norm_num at this

/-- (bridge) The name of `safeguard_C26_needs_order` through release 48 (safeguard C26, row 257 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_257_needs_order :
    ¬ ∀ (x πc πu : ℝ), 0 ≤ x → πu ≤ x * πc + (1 - x) * πu := by
  exact safeguard_C26_needs_order

open Classical in
/-- `safeguard_F29_rank` needs exchangeability: with one outcome in which the configuration's statistic is `1` and the
control's `0`, the configuration is strictly above its control with chance `1`, not at most `1/2`. -/
theorem safeguard_F29_needs_exchangeability :
    ¬ ∀ (w : Unit → ℝ) (X : Unit → Fin 2 → ℝ), (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 →
      ((1 : ℝ) + 1) * ∑ ω, (if strictTop (X ω) 0 then w ω else 0) ≤ 1 := by
  intro H
  have htop : strictTop (![1, 0] : Fin 2 → ℝ) 0 := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simp
  have := H (fun _ => 1) (fun _ => ![1, 0]) (fun _ => by norm_num) (by simp)
  simp only [htop, ite_true, Finset.univ_unique, Finset.sum_singleton] at this
  norm_num at this

open Classical in
/-- (bridge) The name of `safeguard_F29_needs_exchangeability` through release 48 (safeguard F29, row 254 of the
supplement's Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_254_needs_exchangeability :
    ¬ ∀ (w : Unit → ℝ) (X : Unit → Fin 2 → ℝ), (∀ ω, 0 ≤ w ω) → ∑ ω, w ω = 1 →
      ((1 : ℝ) + 1) * ∑ ω, (if strictTop (X ω) 0 then w ω else 0) ≤ 1 := by
  exact safeguard_F29_needs_exchangeability

/-- `safeguard_C28_doubled` cannot drop the doubling: at `k = 1`, `q̄ = 1/2` and `x = (1, 0)`, the left side is `1`,
while `Σ_i C(k, i) q̄^{k−i} x_i` is `1/2`. -/
theorem safeguard_C28_needs_doubling :
    ¬ ∀ (q : ℝ) (x : ℕ → ℝ) (k : ℕ), 0 ≤ q → (∀ i, 0 ≤ x i) →
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * q ^ (k - j) *
          (∑ i ∈ range (j + 1), (j.choose i : ℝ) * q ^ (j - i) * x i) ≤
        ∑ i ∈ range (k + 1), (k.choose i : ℝ) * q ^ (k - i) * x i := by
  intro H
  have := H (1 / 2) (fun i => if i = 0 then 1 else 0) 1 (by norm_num) (fun i => by split_ifs <;> norm_num)
  simp [Finset.sum_range_succ] at this
  norm_num at this

/-- (bridge) The name of `safeguard_C28_needs_doubling` through release 48 (safeguard C28, row 263 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_263_needs_doubling :
    ¬ ∀ (q : ℝ) (x : ℕ → ℝ) (k : ℕ), 0 ≤ q → (∀ i, 0 ≤ x i) →
      ∑ j ∈ range (k + 1), (k.choose j : ℝ) * q ^ (k - j) *
          (∑ i ∈ range (j + 1), (j.choose i : ℝ) * q ^ (j - i) * x i) ≤
        ∑ i ∈ range (k + 1), (k.choose i : ℝ) * q ^ (k - i) * x i := by
  exact safeguard_C28_needs_doubling

/-- `safeguard_A3_known_panel`: when authorizers know the panel (`η = 1`), Proposition 7.1's conclusion that one more
authorizer lowers the escape chance fails: at `r = 1/2`, one authorizer passes with chance `1/2` and two together
with chance `9/16`. -/
theorem safeguard_A3_one_more_raises :
    ¬ ∀ (r : ℝ) (k : ℕ), 0 ≤ r → r < 1 → 1 ≤ k →
      (1 - r / ((k : ℝ) + 1)) ^ (k + 1) ≤ (1 - r / k) ^ k := by
  intro H
  have := H (1 / 2) 1 (by norm_num) (by norm_num) le_rfl
  norm_num at this

/-- (bridge) The name of `safeguard_A3_one_more_raises` through release 48 (safeguard A3, row 258 of the supplement's
Section S5.5 in the paper's version 3), kept so that citations of it resolve. -/
theorem row_258_one_more_raises :
    ¬ ∀ (r : ℝ) (k : ℕ), 0 ≤ r → r < 1 → 1 ≤ k →
      (1 - r / ((k : ℝ) + 1)) ^ (k + 1) ≤ (1 - r / k) ^ k := by
  exact safeguard_A3_one_more_raises

end Veil.Menu2Controls
