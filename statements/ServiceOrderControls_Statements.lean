/-
veil: release 55, negative controls for `Veil.ServiceOrder` (Section 13). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/ServiceOrderControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.ServiceOrder

/-!
# Veil.ServiceOrderControls: negative controls for `Veil.ServiceOrder`

Each control drops a premise of Proposition 13.5 on one seat, where even the printed bound `(b + Y0) / r` holds
(`one_seat_first_class`), and keeps the others: no later class may start while the first one waits; no seat may stand
idle while a review waits; and work must not arrive faster than it is done.
-/

open Finset
open Veil.ServiceOrder

namespace Veil.ServiceOrderControls

/-- **Later classes must yield.** One seat of rate `1` works on a later class's review until `1`; an urgent review of size
`1` comes at `1/2`; at `1` the seat starts another review of the later class. It never stands idle and never has more
than `1` in progress; the urgent review ends `5/2` after its admission, past the bound `(1 + 1) / 1`. -/
theorem first_class_needs_yield :
    ∃ P : Pool (Fin 3) (Fin 1), P.AtRate (fun _ => 1) ∧ P.Busy univ {1} ∧ P.InOrder {1} ∧
      (∀ σ, P.inProg univ {1} σ ≤ 1) ∧ (∀ s t, s ≤ t → P.arr {1} s t ≤ 1 + 0 * (t - s)) ∧
      P.stop 1 - P.adm 1 = 5 / 2 ∧ ¬ P.stop 1 - P.adm 1 ≤ (1 + 1) / 1 := by
  sorry

/-- **No seat may stand idle while a review waits.** One review of size `1`, admitted at `0`, is started at `5`, on a seat
that did nothing before. It ends `6` after its admission, past `(1 + 1) / 1`. -/
theorem first_class_needs_busy_seats :
    ∃ P : Pool (Fin 1) (Fin 1), P.AtRate (fun _ => 1) ∧ P.Yields univ univ ∧ P.InOrder univ ∧
      (∀ σ, P.inProg univ univ σ ≤ 1) ∧ (∀ s t, s ≤ t → P.arr univ s t ≤ 1 + 0 * (t - s)) ∧
      P.stop 0 - P.adm 0 = 6 ∧ ¬ P.stop 0 - P.adm 0 ≤ (1 + 1) / 1 := by
  sorry

/-- **Work must not arrive faster than it is done.** Reviews of size `2` come at `0`, `1`, `2`, and `3`, two units of work
a round to one seat of rate `1`, first in, first out. The last ends `5` after its admission, past the bound
`(2 + 2) / 1`; each further review would wait one round longer. -/
theorem first_class_needs_rate :
    ∃ P : Pool (Fin 4) (Fin 1), P.AtRate (fun _ => 1) ∧ P.Busy univ univ ∧ P.Yields univ univ ∧ P.InOrder univ ∧
      (∀ σ, P.inProg univ univ σ ≤ 2) ∧ (∀ s t, s ≤ t → P.arr univ s t ≤ 2 + 2 * (t - s)) ∧
      P.stop 3 - P.adm 3 = 5 ∧ ¬ P.stop 3 - P.adm 3 ≤ (2 + 2) / 1 := by
  sorry

end Veil.ServiceOrderControls
