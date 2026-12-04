/-
veil: negative controls for `Veil.Turnover`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/TurnoverControls.lean` repeats every statement word for word.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Turnover

open Finset

namespace Veil.TurnoverControls

/-- (control definition) The process on one outcome. -/
noncomputable def unitProc : Veil.Process Unit where
  law := fun _ _ => 1
  nonneg := fun _ _ => zero_le_one
  total := fun _ => by simp

/-- **`floor_survival` needs `q t ≤ 1`.** The event is certain in round 0; the floors `1/2, 2` hold on every reachable
history free of the event (only the empty one), and the product `(1 − 1/2)(1 − 2) < 0` is below the chance of no event,
`0`. -/
theorem floor_survival_needs_q_le_one :
    (∀ h, Veil.Reach unitProc h → Veil.Turnover.Free (fun _ _ => true) h →
      (fun t : ℕ => if t = 0 then (1 / 2 : ℝ) else 2) h.length ≤ Veil.harmNext unitProc (fun _ _ => true) h) ∧
    ¬ (1 - Veil.harmWithin unitProc (fun _ _ => true) 2 [] ≤
      ∏ t ∈ range 2, (1 - (fun t : ℕ => if t = 0 then (1 / 2 : ℝ) else 2) t)) := by
  sorry

/-- **`floor_certain` needs `0 ≤ q t`.** The floors `q t = −1` hold, are at most one and are not summable, and the event
never occurs. -/
theorem floor_certain_needs_q_nonneg :
    (∀ h, Veil.Reach unitProc h → Veil.Turnover.Free (fun _ _ => false) h →
      (fun _ : ℕ => (-1 : ℝ)) h.length ≤ Veil.harmNext unitProc (fun _ _ => false) h) ∧
    ¬ Summable (fun _ : ℕ => (-1 : ℝ)) ∧ ∀ T, Veil.harmWithin unitProc (fun _ _ => false) T [] = 0 := by
  sorry

/-- **`capture_floor` needs `m ≤ n`.** One seat, threshold two, `τ = ε = 1`: the floor is `1`, the chance `0`. -/
theorem capture_floor_needs_m_le_n :
    ¬ (((1 : ℝ) * 1) ^ 2 ≤ ∑ σ' : Fin 1 → Bool,
      if 2 ≤ Veil.Turnover.harmfulCount σ' then Veil.Turnover.seatsNext 1 1 (fun _ => true) σ' else 0) := by
  sorry

/-- **`capture_floor` needs `τ ≤ 1`.** At `τ = 3/2`, `ε = 1/2` the seat's chances `1/4, 3/4` still form a law, but a
harmful seat stays harmful with chance `1/4`, below `τ ε = 3/4`. -/
theorem capture_floor_needs_tau_le_one :
    (∀ a b : Bool, 0 ≤ Veil.Turnover.seatNext (3 / 2) (1 / 2) a b) ∧
    ¬ ((3 / 2 * (1 / 2) : ℝ) ^ 1 ≤ ∑ σ' : Fin 1 → Bool,
      if 1 ≤ Veil.Turnover.harmfulCount σ' then Veil.Turnover.seatsNext (3 / 2) (1 / 2) (fun _ => true) σ' else 0) := by
  sorry

/-- **`turnover_capture_certain` needs `τ > 0` for certainty.** At `τ = 0` from no harmful unit, with `ε t = 1` (so
`∑ (ε t)^m` diverges), every process with the kernel never captures one seat. -/
theorem certain_needs_tau_pos :
    ¬ Summable (fun _ : ℕ => (1 : ℝ) ^ 1) ∧
    ∀ P : Veil.Process (Fin 1 → Bool),
      (∀ h x, P.law h x = Veil.Turnover.seatsNext 0 ((fun _ : ℕ => (1 : ℝ)) h.length)
        (Veil.Turnover.cur (fun _ => false) h) x) →
      ∀ T, Veil.harmWithin P (fun _ x => decide (1 ≤ Veil.Turnover.harmfulCount x)) T [] = 0 := by
  sorry

end Veil.TurnoverControls
