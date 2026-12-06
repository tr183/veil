/-
veil: negative controls for `Veil.Review12`. PROOFS, 6 December 2026.
The statements are those of statements/Review12Controls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed (every
other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names the instance.
Controls show which premises carry weight.
-/
import Veil.Review12

open scoped BigOperators

namespace Veil.Review12Controls

open Veil Veil.Review12

noncomputable section

/-- **Lowering the count is not a bound (finding 1(d), control).** In the report's example (`halfRouting`, at most one
party and one lineage), the worst case once lineage `A` is cleared, `3/2`, is not at most the worst case with every
lineage still a candidate and the count lowered by one, `1`: a certificate removes the lineage it clears from the
candidates; it does not lower `m_L`. -/
theorem decrement_not_bound :
    ¬ (clearedWorst halfRouting 1 1 {1} ≤ clearedWorst halfRouting 1 (1 - 1) Finset.univ) := by
  obtain ⟨h1, -, h3, -⟩ := cleared_example
  rw [h1, show (1 : ℕ) - 1 = 0 from rfl, h3]
  norm_num

/-- **`clearedWorst_empty` needs `m` at most the number of parties (control).** With one party holding one unit of work
on one lineage and `m = 2`, every lineage cleared, the adversary still controls the unit (it holds the party), while
`Top_2` of one party is `0` by convention. -/
theorem clearedWorst_empty_needs_hm :
    clearedWorst (fun (_ : Fin 1) (_ : Unit) => (1 : ℝ)) 2 0 ∅ = 1 ∧
      topSum 2 (fun p : Fin 1 => ∑ l : Unit, (fun (_ : Fin 1) (_ : Unit) => (1 : ℝ)) p l) = 0 := by
  constructor
  · apply le_antisymm
    · refine clearedWorst_le _ 2 0 ∅ 1 fun A B _ _ _ => ?_
      refine (lineageWork_le_total _ (fun _ _ => zero_le_one) A B).trans ?_
      simp
    · refine le_trans (le_of_eq ?_) (le_clearedWorst _ 2 0 ∅ Finset.univ ∅ (by simp) (by simp) (by simp))
      simp [lineageWork]
  · exact topSum_of_lt _ (by simp)

/-- **The tolerance on record is not a bound given the history (finding 2(a), control).** In the report's two rounds,
where every debit follows the amendment rule, the chance of a harm on the histories whose recorded tolerance is `1/10`
is not at most `1/10`. -/
theorem recorded_tolerance_not_bound :
    ¬ ((∑ x1 : Bool, ∑ x2 : Bool,
          if amendTol [x2, x1] = 1 / 10 ∧ (x1 || x2) = true then pathChance amend [x2, x1] else 0) /
        (∑ x1 : Bool, ∑ x2 : Bool, if amendTol [x2, x1] = 1 / 10 then pathChance amend [x2, x1] else 0) ≤ 1 / 10) := by
  obtain ⟨-, -, -, -, h, -⟩ := raised_tolerance
  rw [h]
  norm_num

/-- **`ledger_ceiling` needs the allotments to cover each round (control).** In the report's two rounds with every
allotment `0`, the ceiling `0` binds every history, and the chance of a harm within two rounds is `19/100`, above the
bound `0` (the certificates sure). -/
theorem ledger_ceiling_needs_hcover :
    (∀ h : List Bool, spent (fun _ : List Bool => (0 : ℝ)) h + 0 ≤ 0) ∧
      ¬ (harmWithin amend harmR 2 [] ≤ failWithin amend (fun _ => true) 2 [] + 0) := by
  have hs : ∀ h : List Bool, spent (fun _ : List Bool => (0 : ℝ)) h = 0 := by
    intro h
    induction h with
    | nil => rfl
    | cons x h ih => rw [spent, ih]; norm_num
  refine ⟨fun h => by rw [hs]; norm_num, ?_⟩
  obtain ⟨h1, -⟩ := raised_tolerance
  rw [h1, failWithin_true]
  norm_num

/-- **A falling mixture does not bound the blind-round chance's trend (finding 5, control).** It is not true that for
all `s, b ∈ [0, 1]` at two observations, a mixture `p = s + (1 − s) b` that falls makes `s` fall too: `s = 0, b = 1/5`
then `s = 1/10, b = 0`. -/
theorem falling_mixture_not_falling_blind :
    ¬ (∀ s₁ b₁ s₂ b₂ : ℝ, 0 ≤ s₁ → s₁ ≤ 1 → 0 ≤ b₁ → b₁ ≤ 1 → 0 ≤ s₂ → s₂ ≤ 1 → 0 ≤ b₂ → b₂ ≤ 1 →
        s₂ + (1 - s₂) * b₂ ≤ s₁ + (1 - s₁) * b₁ → s₂ ≤ s₁) := by
  intro h
  have := h 0 (1 / 5) (1 / 10) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this

/-- **`escape_summable_of_multiplier` needs the multiplier bounded away from zero (finding 6, control).** With the
multiplier `γ_t · k = 2^(−t) · 1` and the escape chance `1/2` in every round, the charges have a finite sum and the
escape chances do not. -/
theorem escape_summable_needs_hg :
    Summable (fun t : ℕ => (1 / 2 : ℝ) ^ t * (1 / 2)) ∧ ¬ Summable (fun _ : ℕ => (1 / 2 : ℝ)) := by
  obtain ⟨h1, h2⟩ := charge_summable_escape_not 1 1
  refine ⟨?_, h2⟩
  have := h1.summable
  simpa using this

/-- **People affected over the needs is not the per-need rate (finding 7, control).** In the report's block, one
person with both of two needs failed, the count of people over the needs is not the rate of failed needs. -/
theorem people_over_needs_not_rate :
    (((Finset.univ : Finset (Fin 2)).image (fun _ => (0 : Fin 1))).card : ℝ) / 2 ≠
      ((Finset.univ : Finset (Fin 2)).card : ℝ) / 2 := by
  obtain ⟨-, h1, h2⟩ := needs_and_people (Finset.univ : Finset (Fin 2)) (fun _ => (0 : Fin 1))
  rw [h1, h2]
  norm_num

end

end Veil.Review12Controls
