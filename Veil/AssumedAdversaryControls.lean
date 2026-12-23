/-
veil: release 56, negative controls for `Veil.AssumedAdversary` (Proposition 10.10(e)). PROOFS, 23 December 2026.
The statements are those of statements/AssumedAdversaryControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.AssumedAdversary

/-!
# Veil.AssumedAdversaryControls: what Proposition 10.10(e) rests on

1. `certificate_needed`: at `ῑ = 1` coverage can lower nothing.
2. `common_share_needed`: a fall of one party's share alone can lower nothing.
3. `held_party_needed`: `m ≥ 1`.
4. `plan_decided_route_gains_nothing`: against an adversary whose work runs where the plan puts it, coverage short of
   the switch lowers nothing.
-/

open Veil.Install
open Veil.AssumedAdversary

namespace Veil.AssumedAdversaryControls

/-- **A certificate is needed (control for Proposition 10.10(e)).** At `ῑ = 1`, with one party, `γ = 1`, `u = 0`, `u° =
2`, and nothing refused by the checks, serving all is least at the shares `1/2` and `1`, and the least hazard is `1` at
both. -/
theorem certificate_needed :
    leastAssumed 1 1 1 0 (fun _ : Fin 1 => 1 / 2) (fun _ => 0) (fun _ => 2) (fun _ => 1) = 1 ∧
      leastAssumed 1 1 1 0 (fun _ : Fin 1 => 1) (fun _ => 0) (fun _ => 2) (fun _ => 1) = 1 := by
  have key : ∀ l : ℝ, 1 / 2 ≤ l → l ≤ 1 →
      leastAssumed 1 1 1 0 (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 2) (fun _ => 1) = 1 := by
    intro l h1 h2
    obtain ⟨e, he, h3, h4⟩ := least_attained 1 1 1 0 (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 2) (fun _ => 1)
      fun _ => zero_le_one
    have h5 := serve_all_least 1 (by simp) 1 1 0 (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 2) (fun _ => 1) e
      zero_le_one zero_le_one (fun _ => h2) he.2 fun _ => by simp only [ownHazard]; linarith
    have h6 : assumedHazard 1 1 1 0 (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 2) (fun _ => 1) (fun _ => 1) = 1 := by
      unfold assumedHazard
      rw [show (fun _ : Fin 1 => (1 : ℝ) * (l * 1 + 1 * (1 - l) * 1)) = fun _ => 1 from by funext p; ring,
        blind_topSum_const 1 _ (by simp)]
      simp [ownHazard]
    rw [h3]
    exact le_antisymm ((h4 _ ⟨fun _ => zero_le_one, le_rfl⟩).trans h6.le) (h6.ge.trans h5)
  exact ⟨key _ le_rfl (by norm_num), key _ (by norm_num) le_rfl⟩

/-- **The share must be common (control for Proposition 10.10(e)).** Of two parties with demands `4` and `1` the
adversary holds one. A fall of the smaller party's share from `1/2` to `1/4` leaves the least hazard at `4`, since the
worst case does not count it. -/
theorem common_share_needed :
    let D : Fin 2 → ℝ := ![4, 1]
    leastAssumed 1 1 0 0 ![1, 1 / 4] (fun _ => 0) (fun _ => 0) D = 4 ∧
      leastAssumed 1 1 0 0 ![1, 1 / 2] (fun _ => 0) (fun _ => 0) D = 4 := by
  intro D
  have hD : ∀ p, 0 ≤ D p := fun p => by fin_cases p <;> simp [D]
  have key : ∀ l : ℝ, 0 ≤ l → l ≤ 1 → leastAssumed 1 1 0 0 ![1, l] (fun _ => 0) (fun _ => 0) D = 4 := by
    intro l h0 h1
    obtain ⟨e, he, h3, -⟩ := least_attained 1 1 0 0 ![1, l] (fun _ => 0) (fun _ => 0) D hD
    rw [h3]
    unfold assumedHazard
    have h4 : ∀ p : Fin 2, (1 : ℝ) * (![1, l] p * D p + 0 * (1 - ![1, l] p) * e p) ≤ 4 := fun p => by
      fin_cases p
      · simp [D]
      · simp [D]; linarith
    have h5 := blind_topSum_le_of_cap 1 _ 4 (by simp) h4
    have h6 := blind_le_topSum 1 (fun p : Fin 2 => (1 : ℝ) * (![1, l] p * D p + 0 * (1 - ![1, l] p) * e p)) {0}
      (by simp)
    simp only [Finset.sum_singleton] at h6
    norm_num [D] at h6
    have h7 : ∑ p, (ownHazard 0 ![1, l] (fun _ => 0) (fun _ => 0) p * e p + ![1, l] p * 0 * (D p - e p)) = 0 := by
      simp [ownHazard]
    rw [h7, add_zero]
    rw [Nat.cast_one, one_mul] at h5
    refine le_antisymm h5 (h6.trans (le_of_eq ?_))
    congr 1; funext p; simp [D]
  exact ⟨key _ (by norm_num) (by norm_num), key _ (by norm_num) (by norm_num)⟩

/-- **The adversary must hold a party (control for Proposition 10.10(e)).** With `m = 0` and no hazard of the parties'
own, the least hazard is `0` at every share. -/
theorem held_party_needed (l : ℝ) :
    leastAssumed 0 1 0 0 (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 0) (fun _ => 1) = 0 := by
  obtain ⟨e, he, h3, -⟩ := least_attained 0 1 0 0 (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 0) (fun _ => 1)
    fun _ => zero_le_one
  rw [h3]
  unfold assumedHazard
  obtain ⟨A, hA, hAe⟩ := blind_exists_topSum_eq 0 (fun p : Fin 1 => (1 : ℝ) * (l * 1 + 0 * (1 - l) * e p)) (by simp)
  rw [← hAe, Finset.card_eq_zero.1 hA]
  simp [ownHazard]

/-- **Against the milder adversary coverage can gain nothing (control for Proposition 10.10(e)).** With one party, `γ =
1`, `ῑ = 1/5`, no hazard of the party's own, and an adversary whose work runs where the plan puts it, the least hazard
is `1/5` at every share from `1/5` to `1`. -/
theorem plan_decided_route_gains_nothing :
    let H : ℝ → ℝ → ℝ := fun l x => riskHazard 1 1 (1 / 5) (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (fun _ => x)
    ∀ l ∈ Set.Icc (1 / 5 : ℝ) 1, IsLeast (H l '' Set.Icc 0 1) (1 / 5) := by
  intro H l hl
  have h1 : H l = fun x => 1 / 5 * x + l * (1 - x) := by
    funext x
    simp only [H, riskHazard]
    rw [blind_topSum_const 1 _ (by simp)]
    simp
  rw [h1]
  have h2 := least_of_ends (1 / 5) l
  rwa [min_eq_left hl.1] at h2

end Veil.AssumedAdversaryControls
