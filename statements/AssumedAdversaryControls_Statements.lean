/-
veil: release 56, negative controls for `Veil.AssumedAdversary` (Proposition 10.10(e)). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/AssumedAdversaryControls.lean` repeats every statement word for word. Helper lemmas carry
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
  sorry

/-- **The share must be common (control for Proposition 10.10(e)).** Of two parties with demands `4` and `1` the
adversary holds one. A fall of the smaller party's share from `1/2` to `1/4` leaves the least hazard at `4`, since the
worst case does not count it. -/
theorem common_share_needed :
    let D : Fin 2 → ℝ := ![4, 1]
    leastAssumed 1 1 0 0 ![1, 1 / 4] (fun _ => 0) (fun _ => 0) D = 4 ∧
      leastAssumed 1 1 0 0 ![1, 1 / 2] (fun _ => 0) (fun _ => 0) D = 4 := by
  sorry

/-- **The adversary must hold a party (control for Proposition 10.10(e)).** With `m = 0` and no hazard of the parties'
own, the least hazard is `0` at every share. -/
theorem held_party_needed (l : ℝ) :
    leastAssumed 0 1 0 0 (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 0) (fun _ => 1) = 0 := by
  sorry

/-- **Against the milder adversary coverage can gain nothing (control for Proposition 10.10(e)).** With one party, `γ =
1`, `ῑ = 1/5`, no hazard of the party's own, and an adversary whose work runs where the plan puts it, the least hazard
is `1/5` at every share from `1/5` to `1`. -/
theorem plan_decided_route_gains_nothing :
    let H : ℝ → ℝ → ℝ := fun l x => riskHazard 1 1 (1 / 5) (fun _ : Fin 1 => l) (fun _ => 0) (fun _ => 0) (fun _ => 1)
      (fun _ => x)
    ∀ l ∈ Set.Icc (1 / 5 : ℝ) 1, IsLeast (H l '' Set.Icc 0 1) (1 / 5) := by
  sorry

end Veil.AssumedAdversaryControls
