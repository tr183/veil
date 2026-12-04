/-
veil: negative controls for `Veil.Lifetime`. PROOFS, 4 December 2026.
The statements are those of statements/LifetimeControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Lifetime

open scoped BigOperators

namespace Veil.LifetimeControls

open Veil Veil.Lifetime

/-- **Control for `lifetime_wrongful`: the per-identity bound `w·J` does not bound a life.** With the cap `J = 1`, an
honest party that exits at the cap and returns as a newcomer faces one trial a round. At `w = 1/2`, two rounds give a
wrongful finding with chance `3/4`, more than `w·J = 1/2`, and within `w·E[N_2] = 1`. -/
theorem cap_not_lifetime_bound :
    (1 / 2 : ℝ) * 1 < firstHarm (fun _ _ => (1 / 2 : ℝ)) (fun (_ : List Bool) (x : Bool) => x) 2 [] ∧
      firstHarm (fun _ _ => (1 / 2 : ℝ)) (fun (_ : List Bool) (x : Bool) => x) 2 [] ≤
        1 / 2 * expTotal (fun _ _ => (1 / 2 : ℝ)) (fun (_ : List Bool) (_ : Bool) => (1 : ℝ)) 2 [] := by
  have hf : firstHarm (fun _ _ => (1 / 2 : ℝ)) (fun (_ : List Bool) (x : Bool) => x) 2 [] = 3 / 4 := by
    norm_num [firstHarm, Fintype.sum_bool]
  have he : expTotal (fun _ _ => (1 / 2 : ℝ)) (fun (_ : List Bool) (_ : Bool) => (1 : ℝ)) 2 [] = 2 := by
    norm_num [expTotal, Fintype.sum_bool]
  rw [hf, he]
  norm_num

/-- **Control for `lifetime_rate`: the law must sum to one.** With weights `1` on an outcome with one trial and a
finding and `2` on an outcome with neither (summing to `3`), the per-round premises hold at `w = 1` and rate `r = 1`
(`E[found] = 1 ≤ 1·E[nt] = 1 ≤ r`), while the chance of a finding within two rounds read off the same weights is
`1 + 2·1 = 3`, more than `w·(r₀ + r₁) = 2`. -/
theorem rate_needs_law_one :
    ¬ ∀ (law : List Bool → Bool → ℝ) (nt : List Bool → Bool → ℝ),
      (∀ h x, 0 ≤ law h x) → (∀ h x, 0 ≤ nt h x) →
      (∀ h, raceReach law h →
        ∑ x, law h x * (if x then 1 else 0) ≤ 1 * ∑ x, law h x * nt h x) →
      (∀ h, raceReach law h → ∑ x, law h x * nt h x ≤ 1) →
      firstHarm law (fun _ x => x) 2 [] ≤ 1 * ∑ i ∈ Finset.range 2, (1 : ℝ) := by
  intro h
  have h1 := h (fun _ x => if x then 1 else 2) (fun _ x => if x then 1 else 0)
    (fun _ x => by split_ifs <;> norm_num) (fun _ x => by split_ifs <;> norm_num)
    (fun _ _ => by simp) (fun _ _ => by simp)
  norm_num [firstHarm, Fintype.sum_bool] at h1

end Veil.LifetimeControls
