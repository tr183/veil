/-
veil: negative controls for `Veil.Review11`. STATEMENTS, 6 December 2026.
Every proof here is `sorry`. The proof file `Veil/Review11Controls.lean` repeats every statement word for word. This
file was made from the proof file by replacing each proof with `sorry`.
-/
import Veil.Review11
import Veil.LevelsII

open scoped BigOperators

namespace Veil.Review11Controls

open Veil Veil.Review11

noncomputable section

/-- (helper) With one party, `Top_1` is its exposure. -/
theorem topSum_fin_one (v : Fin 1 → ℝ) : topSum 1 v = v 0 := by
  sorry

/-- (helper) The hazard of the control's one-party round: `γ = −1`, `λ = 0`, `u = 0`, `u° = 0`, demand `1`. -/
theorem neg_hazard_eq (ib : ℝ) (e : Fin 1 → ℝ) :
    riskHazard 1 (-1) ib (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) e = -(ib * e 0) := by
  sorry

/-- **`leastHazard_mono` needs `γ ≥ 0` (control).** With one party held (`m = 1`), potency `γ = −1`, `λ = 0`, `u = 0`,
`u° = 0` and demand `1`, raising the escape bound from `0` to `1` lowers the least hazard `H*` from `0` to at most
`−1`: with a negative potency the hazard falls as the escape bound rises. -/
theorem leastHazard_mono_needs_hg :
    Guarantee2.leastHazard 1 (-1) 1 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) <
      Guarantee2.leastHazard 1 (-1) 0 (fun _ : Fin 1 => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) := by
  sorry

/-- **`scalar_admitted_iff` needs `xstar ≥ 0` (control).** At the rate `r_lo = 0`, `g_hi = 1`, `D = 0`, `e = 0` and
the threshold `xstar = −1`, the right side `0 ≤ 0` holds and the left side fails (the bound of round `0` is `0`,
above `−1`): the equivalence is false. -/
theorem scalar_admitted_needs_hx :
    ¬ ((∀ t u, Stock3.delayBound (Matrix.of fun _ _ : Unit => 1 - 0) (fun _ => 1) 0
        (fun s => if s ≤ t then (0 : ℝ) else 0) (fun _ => 0) u () ≤ -1) ↔
      (0 : ℝ) ≤ 0 * -1 / (1 * (1 + 0 * ((0 : ℕ) : ℝ)))) := by
  sorry

end

end Veil.Review11Controls
