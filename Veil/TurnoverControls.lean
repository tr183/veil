/-
veil: negative controls for `Veil.Turnover`. PROOFS, 4 December 2026.
The statements are those of statements/TurnoverControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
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
  refine ⟨fun h _ hf => ?_, ?_⟩
  · cases h with
    | nil => simp [Veil.harmNext, unitProc]; norm_num
    | cons y h => exact absurd hf.2 (by simp)
  · simp [Veil.harmWithin, unitProc, Finset.prod_range_succ]
    norm_num

/-- **`floor_certain` needs `0 ≤ q t`.** The floors `q t = −1` hold, are at most one and are not summable, and the event
never occurs. -/
theorem floor_certain_needs_q_nonneg :
    (∀ h, Veil.Reach unitProc h → Veil.Turnover.Free (fun _ _ => false) h →
      (fun _ : ℕ => (-1 : ℝ)) h.length ≤ Veil.harmNext unitProc (fun _ _ => false) h) ∧
    ¬ Summable (fun _ : ℕ => (-1 : ℝ)) ∧ ∀ T, Veil.harmWithin unitProc (fun _ _ => false) T [] = 0 := by
  refine ⟨fun h _ _ => ?_, fun hs => ?_, fun T => ?_⟩
  · simp [Veil.harmNext, unitProc]
  · have h2 := tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds
    norm_num at h2
  · have key : ∀ T h, Veil.harmWithin unitProc (fun _ _ => false) T h = 0 := by
      intro T
      induction T with
      | zero => intro h; simp [Veil.harmWithin]
      | succ T ih => intro h; rw [Veil.harmWithin]; simp [ih]
    exact key T []

/-- **`capture_floor` needs `m ≤ n`.** One seat, threshold two, `τ = ε = 1`: the floor is `1`, the chance `0`. -/
theorem capture_floor_needs_m_le_n :
    ¬ (((1 : ℝ) * 1) ^ 2 ≤ ∑ σ' : Fin 1 → Bool,
      if 2 ≤ Veil.Turnover.harmfulCount σ' then Veil.Turnover.seatsNext 1 1 (fun _ => true) σ' else 0) := by
  have h0 : ∀ σ' : Fin 1 → Bool, ¬ (2 ≤ Veil.Turnover.harmfulCount σ') := by
    intro σ'
    have : Veil.Turnover.harmfulCount σ' ≤ 1 := by
      unfold Veil.Turnover.harmfulCount
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    omega
  simp [h0]

/-- **`capture_floor` needs `τ ≤ 1`.** At `τ = 3/2`, `ε = 1/2` the seat's chances `1/4, 3/4` still form a law, but a
harmful seat stays harmful with chance `1/4`, below `τ ε = 3/4`. -/
theorem capture_floor_needs_tau_le_one :
    (∀ a b : Bool, 0 ≤ Veil.Turnover.seatNext (3 / 2) (1 / 2) a b) ∧
    ¬ ((3 / 2 * (1 / 2) : ℝ) ^ 1 ≤ ∑ σ' : Fin 1 → Bool,
      if 1 ≤ Veil.Turnover.harmfulCount σ' then Veil.Turnover.seatsNext (3 / 2) (1 / 2) (fun _ => true) σ' else 0) := by
  refine ⟨fun a b => ?_, ?_⟩
  · cases a <;> cases b <;> norm_num [Veil.Turnover.seatNext]
  · rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
    simp [Veil.Turnover.seatsNext, Veil.Turnover.seatNext, Veil.Turnover.harmfulCount, Equiv.funUnique]
    norm_num

/-- **`turnover_capture_certain` needs `τ > 0` for certainty.** At `τ = 0` from no harmful unit, with `ε t = 1` (so
`∑ (ε t)^m` diverges), every process with the kernel never captures one seat. -/
theorem certain_needs_tau_pos :
    ¬ Summable (fun _ : ℕ => (1 : ℝ) ^ 1) ∧
    ∀ P : Veil.Process (Fin 1 → Bool),
      (∀ h x, P.law h x = Veil.Turnover.seatsNext 0 ((fun _ : ℕ => (1 : ℝ)) h.length)
        (Veil.Turnover.cur (fun _ => false) h) x) →
      ∀ T, Veil.harmWithin P (fun _ x => decide (1 ≤ Veil.Turnover.harmfulCount x)) T [] = 0 := by
  refine ⟨fun hs => ?_, fun P hlaw T => ?_⟩
  · have h2 := tendsto_nhds_unique hs.tendsto_atTop_zero tendsto_const_nhds
    norm_num at h2
  · have key : ∀ T h, Veil.Turnover.cur (fun _ : Fin 1 => false) h = (fun _ => false) →
        Veil.harmWithin P (fun _ x => decide (1 ≤ Veil.Turnover.harmfulCount x)) T h = 0 := by
      intro T
      induction T with
      | zero => intro h _; simp [Veil.harmWithin]
      | succ T ih =>
        intro h hc
        rw [Veil.harmWithin, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
        have e1 : P.law h ((Equiv.funUnique (Fin 1) Bool).symm true) = 0 := by
          rw [hlaw, hc]
          simp [Veil.Turnover.seatsNext, Veil.Turnover.seatNext, Equiv.funUnique]
        have e2 : (Equiv.funUnique (Fin 1) Bool).symm false = (fun _ => false) := rfl
        rw [e1, zero_mul, zero_add, e2, ih ((fun _ => false) :: h) rfl]
        simp [Veil.Turnover.harmfulCount]
    exact key T [] rfl

end Veil.TurnoverControls
