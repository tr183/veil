/-
veil: release 48, negative controls for `Veil.Advise` (Section 10). PROOFS, 9 December 2026.
The statements are those of statements/AdviseControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Advise
import Veil.MeasuredII
import Veil.Leftovers

/-!
# Veil.AdviseControls: negative controls for `Veil.Advise`

Each control shows what goes wrong when one of the advice's premises is dropped: a greedy choice in place of the
search, an objective that is not monotone, a safeguard that moves two terms entered as two, certificates on one
term multiplied as if independent, two safeguards that interact composed by the best certificate, a cost below zero
in the bound on what an open block can take, and audits at a rate of zero. Each checks the arithmetic of its stated
example.
-/

namespace Veil.AdviseControls

open Veil.Advise

/-- **Greedy by reduction per unit of cost is not optimal.** One term at `1`; safeguard A costs `1` and certifies
`1/2`, B costs `2` and certifies `1/10`; the budget is `2`. A has the larger reduction per unit of cost, so a greedy
choice takes it first, and the budget then left does not pay for B: greedy ends at `1/2`. B alone gives `1/10`. -/
theorem greedy_not_optimal :
    (1 - 1 / 2 : ℝ) / 1 > (1 - 1 / 10) / 2 ∧ (1 : ℕ) + 2 > 2 ∧ (2 : ℕ) ≤ 2 ∧
      min (1 : ℝ) (1 / 10) < min 1 (1 / 2) := by
  norm_num

/-- (helper) One block of three levels: costs `0, 1, 1`. -/
def nmCost : ∀ _ : Unit, Fin 3 → ℕ := fun _ i => if i = 0 then 0 else 1

/-- (helper) One block of three levels: values `1, 3/5, 0`. -/
noncomputable def nmVal : ∀ _ : Unit, Fin 3 → ℝ := fun _ i => if i = 0 then 1 else if i = 1 then 3 / 5 else 0

/-- **An objective that is not monotone breaks the reduction to the frontier.** In a block whose levels cost `0`,
`1`, `1` and certify `1`, `3/5`, `0`, the level certifying `3/5` is off the frontier (the level certifying `0` costs
the same and certifies less). With the objective `(w − 1/2)²`, which is not monotone, that level is strictly better
than every level on the frontier, within a budget of `1`: `1/100` against `1/4`. -/
theorem nonmonotone_breaks_frontier :
    (1 : Fin 3) ∉ front (X := fun _ : Unit => Fin 3) (V := fun _ => ℝ) nmCost nmVal () ∧
      nmCost () 1 ≤ 1 ∧
      ∀ i ∈ front (X := fun _ : Unit => Fin 3) (V := fun _ => ℝ) nmCost nmVal (),
        (nmVal () 1 - 1 / 2) ^ 2 < (nmVal () i - 1 / 2) ^ 2 := by
  have h1 : (1 : Fin 3) ∉ front (X := fun _ : Unit => Fin 3) (V := fun _ => ℝ) nmCost nmVal () := by
    simp only [front, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
    exact ⟨2, by norm_num [Dom, nmCost, nmVal], by norm_num [Dom, nmCost, nmVal]⟩
  refine ⟨h1, by norm_num [nmCost], fun i hi => ?_⟩
  have hi1 : i ≠ 1 := fun h => h1 (h ▸ hi)
  fin_cases i
  · norm_num [nmVal]
  · exact absurd rfl hi1
  · norm_num [nmVal]

/-- **A safeguard that moves two terms is one block.** One safeguard, at cost `1`, certifies `0` for two terms whose
values are `1` without it. Entered as two blocks with its cost charged to the first, the second block offers `0` at
no cost: within a budget of `0` the split entry claims `0` for a route through the second term, while the only
configuration within that budget, the safeguard off, leaves the term at `1`. -/
theorem split_lever_overclaims :
    let cst : Bool → ℕ := fun on => if on then 1 else 0
    let t₂ : Bool → ℝ := fun on => if on then 0 else 1
    (∀ on, cst on ≤ 0 → t₂ on = 1) ∧ ((0 : ℕ) ≤ 0 ∧ t₂ true = 0) := by
  intro cst t₂
  refine ⟨fun on h => ?_, by simp [t₂]⟩
  cases on
  · simp [t₂]
  · simp [cst] at h

/-- **Certificates on one term do not multiply.** Two checks that each miss with chance `1/10` may miss on the same
event, and so together with chance `1/10`, not the product `1/100`: the advice combines certificates on one term by
taking the best (`Veil.Advise.best_le`), never the product (the catalog's Section 3.1;
`Veil.MeasuredII.joint_miss_attained`). -/
theorem stacking_overclaims :
    let P : Bool → ℝ := fun b => if b then 1 / 10 else 1 - 1 / 10
    ∑ ω, P ω * (if ω && ω then 1 else 0) = 1 / 10 ∧ (1 / 10 : ℝ) * (1 / 10) < 1 / 10 := by
  intro P
  obtain ⟨⟨-, h2⟩, h3, -⟩ := Veil.MeasuredII.joint_miss_attained (1 / 10) (by norm_num) (by norm_num)
  exact ⟨h2, h3⟩

/-- **Safeguards that interact are certified together, not composed by the best certificate** (the catalog's Section
3.4, the row "Both"; `Veil.Leftovers.worked_menu_table`). Composed term by term by the best certificate, narrower
permissions and the stake-backed restriction would claim a repeat charge of `32` and other charges of `58`, a bound of
`90`: below every row of the table and within the tolerance `100`. Measured together, they certify `103`, above the
tolerance, because enforcing both raises the other charges. -/
theorem both_composed_overclaims :
    min (Veil.Leftovers.menuRow 1).1 (Veil.Leftovers.menuRow 2).1 +
        min (Veil.Leftovers.menuRow 1).2.1 (Veil.Leftovers.menuRow 2).2.1 = 90 ∧
      (∀ i, 90 < Veil.Leftovers.menuTotal i) ∧ Veil.Leftovers.menuTotal 3 = 103 ∧
      100 < Veil.Leftovers.menuTotal 3 := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- **Control for `level_affordable`: costs must not be negative.** Two blocks, one level each, costing `2` and `−1`:
the configuration costs `1`, within a budget of `1`, yet the first block alone spends `2`, more than the budget left
to it when nothing is fixed. -/
theorem affordable_needs_nonneg :
    let c : ∀ _ : Fin 2, Unit → ℤ := fun b _ => if b = 0 then 2 else -1
    cost c (fun _ => ()) ≤ 1 ∧ ¬ (c 0 () + ∑ b' ∈ (∅ : Finset (Fin 2)), c b' () ≤ 1) := by
  intro c
  refine ⟨?_, ?_⟩
  · simp [cost, c, Fin.sum_univ_two]
  · simp [c]

/-- **Control for `audit_excess_le`: audits need a positive rate.** With no audits (`r = 0`), an excess of `1` in
every round meets the premise `x j ≤ E (1 − r)^j` with `E = 1`, and the excesses over all time are not summable:
no bound holds. -/
theorem audit_needs_rate :
    (∀ j : ℕ, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 * (1 - 0) ^ j) ∧ ¬ Summable (fun _ : ℕ => (1 : ℝ)) := by
  refine ⟨fun j => ⟨zero_le_one, by simp⟩, ?_⟩
  rw [summable_const_iff]
  exact one_ne_zero

end Veil.AdviseControls
