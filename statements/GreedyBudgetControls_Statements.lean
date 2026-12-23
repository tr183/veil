/- veil: release 57, controls for Veil.GreedyBudget. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/GreedyBudgetControls.lean` repeats every statement word for word.
Helper lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each
proof with `sorry`.
-/
import Mathlib
import Veil.GreedyBudget

/-!
# Veil.GreedyBudgetControls: what the greedy guarantees of Proposition 10.29(c) need, and their figures

1. Each part of the rule is needed: `greedy_alone_has_no_constant` (one cheap safeguard keeps out one worth any
   multiple of it) and `single_alone_has_no_constant`.
2. Each premise is needed: `monotone_needed` (safeguards that are substitutes in every context, one of which can raise
   the bound: every greedy run and every single safeguard remove `2` of a bound of `n` that others remove in full) and
   `complements_defeat_every_run` (two doors and a decoy: complements, and every run removes `ε` where two doors
   remove `1`, though the run goes on for as long as anything fits).
3. `worked_shares`: `(1 − 1/e)/2` is `0.316` and `1 − 1/e` is `0.632`, to three places. -/

open Finset

namespace Veil.GreedyBudgetControls

open Veil.GreedyBudget

/-- (helper) At unit costs the cost of a set is the number of its safeguards. -/
theorem unit_cost {ι : Type*} (A : Finset ι) : cost (fun _ => (1 : ℝ)) A = A.card := by
  sorry

/-! ## 1. Each part of the rule is needed -/

/-- **Greedy alone has no constant.** Safeguard `true` costs `1` and is worth `2`; `false` costs `N` and is worth `N`;
worths add, and the budget is `N > 2`. Every greedy run takes `true`, after which `false` does not fit, and ends at
`2`, while `false` alone is worth `N`. So the best single safeguard has to be compared. -/
theorem greedy_alone_has_no_constant (N : ℝ) (hN : 2 < N) (f : Finset Bool → ℝ)
    (hf : f = fun S => ∑ x ∈ S, if x then 2 else N) (c : Bool → ℝ) (hc : c = fun x => if x then 1 else N) :
    Submodular f ∧ (∀ A B, A ⊆ B → f A ≤ f B) ∧ f ∅ = 0 ∧ (∀ x, 0 < c x) ∧
      (∀ G, Run f c N ∅ G → f G = 2) ∧ c false ≤ N ∧ f {false} = N := by
  sorry

/-- **The best single safeguard alone has no constant.** Of `n` safeguards, each worth `1` at a cost of `1`, a budget
of `n` buys all, worth `n`, and each alone is worth `1`. -/
theorem single_alone_has_no_constant (n : ℕ) (f : Finset (Fin n) → ℝ) (hf : f = fun S => (S.card : ℝ)) :
    Submodular f ∧ (∀ A B, A ⊆ B → f A ≤ f B) ∧ f ∅ = 0 ∧ cost (fun _ => 1) (univ : Finset (Fin n)) ≤ n ∧
      f univ = n ∧ ∀ x, f {x} = 1 := by
  sorry

/-! ## 2. Each premise is needed -/

/-- (definition) The bound of the next control: with `n` safeguards that each take `1` off a bound of `n`, and one more,
`none`, that takes `2` off and undoes what the others do. -/
noncomputable def undoing (n : ℕ) (I : Finset (Option (Fin n))) : ℝ := n - if none ∈ I then 2 else (I.card : ℝ)

/-- **That no safeguard raises the bound is a premise (Proposition 10.29(c)).** In `undoing n`, `n ≥ 7`, every two
safeguards are substitutes, whatever else is installed, and every cost is `1`. But with the `n` others installed
`none` raises the bound. Every greedy run removes `2`, and no single safeguard removes more, while the `n` others are
within the budget `n` and remove all of the bound, `n`; and `2` is less than `(1 − 1/e)/2` of `n`. -/
theorem monotone_needed (n : ℕ) (hn : 7 ≤ n) :
    Substitutes (undoing n) ∧ (∀ I, 0 ≤ undoing n I) ∧
      (∀ G, Run (removed (undoing n)) (fun _ => 1) n ∅ G → removed (undoing n) G = 2) ∧
      (∀ x, removed (undoing n) {x} ≤ 2) ∧
      (∃ O : Finset (Option (Fin n)), cost (fun _ => 1) O ≤ n ∧ removed (undoing n) O = n ∧
        undoing n O < undoing n (insert none O)) ∧ 2 < (1 - Real.exp (-1)) / 2 * n := by
  sorry

/-- **With complements every greedy run can fail (Proposition 10.29(c)).** Safeguards `0` and `1` close one door each
of two, and remove `1` only together; `2` removes `ε`, any value above `0`; every cost is `1` and the budget is `2`.
No safeguard raises the bound. Every greedy run takes `2` first and can then not close both doors, so it removes `ε`,
and no single safeguard removes more, where the two doors remove `1`. Here the run goes on for as long as anything
fits; in the paper's example of two doors it stops because neither gains anything alone. -/
theorem complements_defeat_every_run (ε : ℝ) (hε : 0 < ε) (f : Finset (Fin 3) → ℝ)
    (hf : f = fun S => (if 0 ∈ S ∧ 1 ∈ S then 1 else 0) + if 2 ∈ S then ε else 0) :
    (∀ A B, A ⊆ B → f A ≤ f B) ∧ f ∅ = 0 ∧ (∀ G, Run f (fun _ => 1) 2 ∅ G → f G = ε) ∧ (∀ x, f {x} ≤ ε) ∧
      cost (fun _ => 1) ({0, 1} : Finset (Fin 3)) ≤ 2 ∧ f {0, 1} = 1 := by
  sorry

/-! ## 3. Figures -/

/-- **The two shares in figures (Proposition 10.29(c)).** `(1 − 1/e)/2` lies between `0.316` and `0.3161`, and `1 − 1/e`
between `0.632` and `0.6322`. -/
theorem worked_shares : 0.316 < (1 - Real.exp (-1)) / 2 ∧ (1 - Real.exp (-1)) / 2 < 0.3161 ∧
    0.632 < 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < 0.6322 := by
  sorry

end Veil.GreedyBudgetControls
