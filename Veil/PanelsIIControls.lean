/-
veil: negative controls for `Veil.PanelsII`. PROOFS, 5 December 2026.
The statements are those of statements/PanelsIIControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.PanelsII

open scoped BigOperators
open Finset Filter Topology

namespace Veil.PanelsIIControls

open Veil.PanelsII

/-- `band_bound` needs plants at the band's upper end: with the pass chance equal to the load on the band `[0, 1]`,
plants run at `1/2` do not bound the load `1`. -/
theorem band_bound_needs_top :
    ¬ ∀ (pass : ℝ → ℝ), MonotoneOn pass (Set.Icc 0 1) → ∀ ℓ ∈ Set.Icc (0 : ℝ) 1, pass ℓ ≤ pass (1 / 2) := by
  intro H
  have := H id monotoneOn_id 1 ⟨by norm_num, le_rfl⟩
  norm_num at this

/-- `classes_add` cannot take the largest bound in place of the sum: two disjoint events of weight `1/2` each, on two
outcomes, have a union of weight `1`. -/
theorem classes_add_not_max :
    ∃ (E : Fin 2 → Fin 2 → Bool),
      (∀ b, ∑ ω, (if E b ω = true then (1 / 2 : ℝ) else 0) ≤ 1 / 2) ∧
        1 / 2 < ∑ ω, (if ∃ b ∈ (univ : Finset (Fin 2)), E b ω = true then (1 / 2 : ℝ) else 0) := by
  refine ⟨fun b ω => decide (b = ω), fun b => ?_, ?_⟩
  · fin_cases b <;> simp [Fin.sum_univ_two]
  · simp [Fin.sum_univ_two]
    norm_num

/-- `redraw_within_state`'s limit needs `h < 1`: a batch that always halts (`h = 1`) never lets the attempt take
effect, however often it is drawn again, while `ρ^k = 1` at `ρ = 1`. -/
theorem redraw_needs_h_lt_one :
    ¬ Tendsto (fun j : ℕ => (1 : ℝ) ^ 1 * (1 - (1 : ℝ) ^ j)) atTop (𝓝 ((1 : ℝ) ^ 1)) := by
  intro H
  have e : (fun j : ℕ => (1 : ℝ) ^ 1 * (1 - (1 : ℝ) ^ j)) = fun _ => 0 := by
    funext j
    simp
  rw [e] at H
  have := tendsto_nhds_unique H tendsto_const_nhds
  norm_num at this

/-- `plants_added_limit` needs `x₀ = (1 − q̄)·θ₀ > 0`: with `θ₀ = 0` a batch never halts outside blind rounds, however
many plants it carries. -/
theorem plants_added_needs_x0 :
    ¬ Tendsto (fun P : ℕ => 1 - (1 - ((1 - (0 : ℝ)) * 0) ^ 1) ^ P) atTop (𝓝 1) := by
  intro H
  have e : (fun P : ℕ => 1 - (1 - ((1 - (0 : ℝ)) * 0) ^ 1) ^ P) = fun _ => 0 := by
    funext P
    simp
  rw [e] at H
  have := tendsto_nhds_unique H tendsto_const_nhds
  norm_num at this

/-- `decaying_count_lt_sqrt` needs `ε_W > 0`: at `ε_W = 0` no trial is covered, and `0 < √0` fails. -/
theorem decaying_count_needs_eps :
    ¬ ((((Finset.Icc 1 1).filter (fun n : ℕ => (1 : ℝ) ≤ 0 / ((n : ℝ) * ((n : ℝ) + 1)))).card : ℝ) <
      Real.sqrt (0 / 1)) := by
  simp

/-- `cap_mono` does not give more trials in every window: one round away after each exit, caps `1` and `2` give the
same number of trials within three rounds. -/
theorem cap_mono_not_strict :
    ¬ ∀ t : ℕ, 0 < t → triedWithin 1 (fun _ => 1) (fun _ => true) t < triedWithin 2 (fun _ => 1) (fun _ => true) t := by
  intro H
  have := H 3 (by norm_num)
  rw [(worked_delay).1, (worked_delay).2.1] at this
  exact lt_irrefl _ this

/-- `cap_mono` needs `J ≥ 1`: with cap `0` the party never exits (`⌊trials/0⌋ = 0`) and is tried every round served,
more often than under cap `1` with one round away. -/
theorem cap_mono_needs_hJ :
    ¬ (triedWithin 0 (fun _ => 1) (fun _ => true) 3 ≤ triedWithin 1 (fun _ => 1) (fun _ => true) 3) := by
  decide

/-- `record_gap_le` needs the bound on total variation: two histories, plants always on the first and use always on
the second; a configuration that never violates on the first and always on the second has violation chance `0` on
plants and `1` in use, with `k = 0`. -/
theorem record_gap_needs_tv :
    ∃ P Q aP aQ : Fin 2 → ℝ, (∀ ω, 0 ≤ P ω) ∧ (∀ ω, 0 ≤ Q ω) ∧ ∑ ω, P ω = 1 ∧ ∑ ω, Q ω = 1 ∧
      (∀ ω, 0 ≤ aP ω) ∧ (∀ ω, aQ ω ≤ 1) ∧ (∀ ω, aQ ω ≤ aP ω + 0) ∧ ∑ ω, P ω * aP ω = 0 ∧
      ∑ ω, Q ω * aQ ω = 1 := by
  refine ⟨![1, 0], ![0, 1], ![0, 1], ![0, 1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (intro ω; fin_cases ω <;> simp)
    | simp [Fin.sum_univ_two]

end Veil.PanelsIIControls
