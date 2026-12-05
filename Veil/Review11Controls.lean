/-
veil: negative controls for `Veil.Review11`. PROOFS, 6 December 2026.
The statements are those of statements/Review11Controls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement dropped or changed (every
other premise kept), or its conclusion changed to a form a reader might expect. Its docstring names the instance.
Controls show which premises carry weight.
-/
import Veil.Review11
import Veil.LevelsII

open scoped BigOperators

namespace Veil.Review11Controls

open Veil Veil.Review11

noncomputable section

/-- (helper) With one party, `Top_1` is its exposure. -/
theorem topSum_fin_one (v : Fin 1 → ℝ) : topSum 1 v = v 0 := by
  rw [LevelsII.topSum_one]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ => by rw [Subsingleton.elim i 0]
  · exact Finset.le_sup' v (Finset.mem_univ 0)

/-- (helper) The hazard of the control's one-party round: `γ = −1`, `λ = 0`, `u = 0`, `u° = 0`, demand `1`. -/
theorem neg_hazard_eq (ib : ℝ) (e : Fin 1 → ℝ) :
    riskHazard 1 (-1) ib (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) e = -(ib * e 0) := by
  unfold riskHazard
  rw [topSum_fin_one]
  simp

/-- **`leastHazard_mono` needs `γ ≥ 0` (control).** With one party held (`m = 1`), potency `γ = −1`, `λ = 0`, `u = 0`,
`u° = 0` and demand `1`, raising the escape bound from `0` to `1` lowers the least hazard `H*` from `0` to at most
`−1`: with a negative potency the hazard falls as the escape bound rises. -/
theorem leastHazard_mono_needs_hg :
    Guarantee2.leastHazard 1 (-1) 1 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) <
      Guarantee2.leastHazard 1 (-1) 0 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) := by
  unfold Guarantee2.leastHazard
  have h0 : (fun e => riskHazard 1 (-1) 0 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) e) ''
      Set.Icc 0 (fun _ => 1) = {0} := by
    ext y
    simp only [Set.mem_image, Set.mem_singleton_iff, neg_hazard_eq, zero_mul, neg_zero]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨0, ⟨le_rfl, fun _ => zero_le_one⟩, rfl⟩
  have hbdd : BddBelow ((fun e => riskHazard 1 (-1) 1 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) e) ''
      Set.Icc 0 (fun _ => 1)) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    simp only [neg_hazard_eq]
    have : e 0 ≤ 1 := he.2 0
    linarith
  have hval : (fun e => riskHazard 1 (-1) 1 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) e)
      (fun _ => 1) = -1 := by
    simp only [neg_hazard_eq]
    norm_num
  have hle := (csInf_le hbdd ⟨fun _ => 1, ⟨fun _ => zero_le_one, le_rfl⟩, rfl⟩).trans_eq hval
  rw [h0, csInf_singleton]
  linarith

/-- **`scalar_admitted_iff` needs `xstar ≥ 0` (control).** At the rate `r_lo = 0`, `g_hi = 1`, `D = 0`, `e = 0` and
the threshold `xstar = −1`, the right side `0 ≤ 0` holds and the left side fails (the bound of round `0` is `0`,
above `−1`): the equivalence is false. -/
theorem scalar_admitted_needs_hx :
    ¬ ((∀ t u, Stock3.delayBound (Matrix.of fun _ _ : Unit => 1 - 0) (fun _ => 1) 0
        (fun s => if s ≤ t then (0 : ℝ) else 0) (fun _ => 0) u () ≤ -1) ↔
      (0 : ℝ) ≤ 0 * -1 / (1 * (1 + 0 * ((0 : ℕ) : ℝ)))) := by
  intro h
  have h1 := h.mpr (by norm_num) 0 0
  rw [scalar_bound_zero] at h1
  norm_num at h1

end

end Veil.Review11Controls
