/-
veil: negative controls for `Veil.Survival`. PROOFS, 4 December 2026.
The statements are those of statements/SurvivalControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Survival

open scoped BigOperators

namespace Veil.SurvivalControls

open Veil Veil.Survival

/-- **Control for `harm_floor_varying`: every `q t ≤ 1`.** If every round harms for certain, only the empty history
is free of harm; the floor's premise holds with `q = (0, 3, 3, …)`, and `1 − (1 − 0)(1 − 3) = 3` is above the chance
`1` of a harm within two rounds. -/
theorem varying_needs_q_le_one :
    ∃ (P : Process Bool) (harm : List Bool → Bool → Bool) (q : ℕ → ℝ),
      (∀ h, Reach P h → HarmFree harm h → q h.length ≤ harmNext P harm h) ∧
        harmWithin P harm 2 [] < 1 - ∏ t ∈ Finset.range 2, (1 - q (0 + t)) := by
  refine ⟨blind_coin, fun _ _ => true, fun t => if t = 0 then 0 else 3, fun h _ hf => ?_, ?_⟩
  · cases h with
    | nil => norm_num [harmNext, Fintype.sum_bool, blind_coin]
    | cons x t => exact absurd hf.2 (by simp)
  · norm_num [harmWithin, Fintype.sum_bool, blind_coin, Finset.prod_range_succ]

/-- **Control for `harm_floor`: the history in the conclusion is free of harm.** A process whose hazard is `1/2`
until the first harm and `0` after it meets the floor `1/2`; from the reachable history `[true]`, which holds a harm,
the chance of a harm in one round is `0`, below `1 − (1 − 1/2)^1`. -/
theorem floor_conclusion_needs_harm_free :
    ∃ (P : Process Bool) (harm : List Bool → Bool → Bool) (q : ℝ),
      (∀ h, Reach P h → HarmFree harm h → q ≤ harmNext P harm h) ∧
        ∃ h, Reach P h ∧ harmWithin P harm 1 h < 1 - (1 - q) ^ 1 := by
  refine ⟨stop, fun _ x => x, 1 / 2, fun h _ hf => ?_, [true], ⟨trivial, by norm_num [stop]⟩, ?_⟩
  · rw [stop_next]
    simp [(free_iff h).mp hf]
  · norm_num [harmWithin, Fintype.sum_bool, stop]

/-- (helper) The outcome `false` for certain at every history. -/
noncomputable def ctl_sure : Process Bool where
  law _ x := if x = true then 0 else 1
  nonneg _ x := by split_ifs <;> norm_num
  total _ := by
    rw [Fintype.sum_bool]
    norm_num

/-- (helper) When only the first round can harm, and `false` is certain and is the harm there, the empty history is
the only reachable history free of harm. -/
theorem ctl_only_root : ∀ h : List Bool, Reach ctl_sure h → HarmFree (fun h x => h.isEmpty && !x) h → h = [] := by
  intro h
  induction h with
  | nil => intro _ _; rfl
  | cons x t ih =>
    intro hr hf
    have ht := ih hr.1 hf.1
    subst ht
    cases x
    · exact absurd hf.2 (by simp)
    · exact absurd hr.2 (by simp [ctl_sure])

/-- **Control for `harm_floor`: the history in the conclusion is reachable.** The outcome is `false` for certain, and
only the first round can harm. The empty history is the only reachable history free of harm, and the floor `1` holds
there; from the history `[true]`, free of harm and of chance `0`, no harm follows. -/
theorem floor_conclusion_needs_reach :
    ∃ (P : Process Bool) (harm : List Bool → Bool → Bool) (q : ℝ),
      (∀ h, Reach P h → HarmFree harm h → q ≤ harmNext P harm h) ∧
        ∃ h, HarmFree harm h ∧ harmWithin P harm 1 h < 1 - (1 - q) ^ 1 := by
  refine ⟨ctl_sure, fun h x => h.isEmpty && !x, 1, fun h hr hf => ?_, [true], ⟨trivial, rfl⟩, ?_⟩
  · rw [ctl_only_root h hr hf]
    norm_num [harmNext, Fintype.sum_bool, ctl_sure]
  · norm_num [harmWithin, Fintype.sum_bool, ctl_sure]

/-- **Control for `harm_exceeds_budget_on_tree`: the floor is positive.** A process that never harms meets the floor
`0`, and its chance of harm stays `0`. -/
theorem budget_needs_floor_pos :
    ∃ (P : Process Bool) (harm : List Bool → Bool → Bool),
      (∀ h, Reach P h → HarmFree harm h → (0 : ℝ) ≤ harmNext P harm h) ∧ ∀ n : ℕ, harmWithin P harm n [] = 0 := by
  refine ⟨blind_coin, fun _ _ => false, fun h _ _ => ?_, fun n => blind_never blind_coin n []⟩
  simp [harmNext]

/-- **Control for `certificate_is_not_a_floor`: the bound is nonnegative.** No process has a chance of harm at most
`−1`. -/
theorem certificate_needs_bound_nonneg :
    ¬ ∃ (P : Process Bool) (harm : List Bool → Bool → Bool), ∀ h, harmNext P harm h ≤ -1 := by
  rintro ⟨P, harm, h⟩
  have h1 := h []
  have h0 : 0 ≤ harmNext P harm [] :=
    Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg [] x) (by split_ifs <;> norm_num)
  linarith

/-- **Control for `union_ge_each`: the weights are nonnegative.** Two outcomes of weights `1` and `−1`, each in one
party's event: the first party's chance is `1`, the union's is `0`. -/
theorem union_ge_needs_weights_nonneg :
    ¬ ∀ (w : Bool → ℝ) (A : Fin 2 → Bool → Bool) (i : Fin 2),
      ∑ ω, (if A i ω = true then w ω else 0) ≤ ∑ ω, (if ∃ j, A j ω = true then w ω else 0) := by
  intro h
  have h1 := h (fun b => if b = true then 1 else -1) (fun j ω => if j = 0 then ω else !ω) 0
  norm_num [Fintype.sum_bool, Fin.exists_fin_two] at h1

/-- **Control for `union_le_sum`: the weights are nonnegative.** One outcome of weight `−1` in both events: the
union has `−1`, the sum `−2`. -/
theorem union_le_needs_weights_nonneg :
    ¬ ∀ (w : Unit → ℝ) (A : Fin 2 → Unit → Bool),
      ∑ ω, (if ∃ j, A j ω = true then w ω else 0) ≤ ∑ j, ∑ ω, (if A j ω = true then w ω else 0) := by
  intro h
  have h1 := h (fun _ => -1) (fun _ _ => true)
  norm_num at h1

/-- **Control for `union_disjoint`: the harms never coincide.** One outcome of weight `1` in both events: the union
has `1`, the sum `2`. -/
theorem union_sum_needs_disjoint :
    ¬ ∀ (w : Unit → ℝ) (A : Fin 2 → Unit → Bool),
      ∑ ω, (if ∃ j, A j ω = true then w ω else 0) = ∑ j, ∑ ω, (if A j ω = true then w ω else 0) := by
  intro h
  have h1 := h (fun _ => 1) (fun _ _ => true)
  norm_num at h1

end Veil.SurvivalControls
