/-
veil: release 57, controls for Veil.TextRemarksII. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/TextRemarksIIControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.TextRemarksII
import Veil.TextRemarksControls

/-!
# Veil.TextRemarksIIControls: what fails without a premise

Each control drops one premise of `Veil.TextRemarksII` and shows its conclusion fail.

1. Equal records (after Proposition 6.1): `unequal_records_gain` without symmetry, `concave_charge_gains` without
   convexity.
2. Decoys (after Proposition 9.5(e)): `refraining_must_not_follow_the_showing` without independence of refraining from
   the showings, a premise that the text's sentence does not repeat; `named_runs_hide_nothing` without exchangeable
   showings; `decoys_witness` meets all the premises.
3. Types (after Proposition 9.4): `seen_history_binds`, where the harm depends on a history of the record.
4. The floor rule (after Proposition 9.9): `limits_must_leave_room`, where `p̄_w + p̄_c > 1`.
5. Vetoes (Section S5.13): `one_cause_two_requests`, where one cause refuses two requests at once.
6. The ceiling (Section S5.13): `nothing_riskier_is_not_enough`, where little refused work runs outside.
7. Boundaries (Section S5.4): `flat_tree_narrow`, a tree that is not binary.
-/

open Finset MeasureTheory ProbabilityTheory
open Veil.TextRemarksII Veil.TextRemarksControls

namespace Veil.TextRemarksIIControls

/-- **With unequal records another plan can serve more (after Proposition 6.1).** For own hazards `1` and `2` the charge
`e₀ + 2 e₁` is convex and strictly increasing, and not symmetric. With demands `(1, 1)` and `θ = 1/2`, the plan
`(1, 1/4)` charges what `x = (1/2, 1/2)` charges, and its total is larger. -/
theorem unequal_records_gain :
    let h : (Fin 2 → ℝ) → ℝ := fun e => e 0 + 2 * e 1
    ConvexOn ℝ (Set.Ici 0) h ∧ StrictMonoOn h (Set.Ici 0) ∧ h ![1, 1 / 4] ≤ h (capped 1 (1 / 2)) ∧
      ∑ p : Fin 2, capped 1 (1 / 2) p < ∑ p, (![1, 1 / 4] : Fin 2 → ℝ) p := by
  sorry

/-- **With a charge that is not convex another plan can serve more (after Proposition 6.1).** The charge `√e₀ + √e₁` is
symmetric and strictly increasing. With demands `(1, 1)` and `θ = 1/2`, the plan `(1, 1/8)` charges less than
`x = (1/2, 1/2)`, and its total is larger. -/
theorem concave_charge_gains :
    let h : (Fin 2 → ℝ) → ℝ := fun e => √(e 0) + √(e 1)
    (∀ (σ : Equiv.Perm (Fin 2)) (e : Fin 2 → ℝ), h (fun p => e (σ p)) = h e) ∧ StrictMonoOn h (Set.Ici 0) ∧
      h ![1, 1 / 8] < h (capped 1 (1 / 2)) ∧ ∑ p : Fin 2, capped 1 (1 / 2) p < ∑ p, (![1, 1 / 8] : Fin 2 → ℝ) p := by
  sorry

/-- (helper) One fair toss. -/
noncomputable abbrev toss : Measure Bool := lawOf fun _ => 1 / 2

/-- (helper) Chances under one fair toss. -/
theorem toss_real (S : Set Bool) [DecidablePred (· ∈ S)] :
    toss.real S = (if true ∈ S then 1 / 2 else 0) + if false ∈ S then 1 / 2 else 0 := by
  sorry

/-- **Refraining must not follow the showings (after Proposition 9.5(e)).** One decoy, `M = 1`: the violation would show
on the item alone or on the decoy alone, each with chance `1/2`, so the showings are exchangeable and never together. A
successor that refrains exactly when only the item would show has `h = 1/2`, and a charge follows with chance `1/2`,
below the `C₀ (1 − h/(M + 1)) = 3/4` that the text states. So the sentence needs the premise of (e), that refraining is
independent of the showings. -/
theorem refraining_must_not_follow_the_showing :
    let A : Bool → Set Bool := fun i => {i}
    let R : Set Bool := {true}
    Exchangeable toss A ∧ toss.real R = 1 / 2 ∧ toss.real (⋃ i, A i) = 1 ∧
      toss.real {ω | (∃ i, i ≠ true ∧ ω ∈ A i) ∨ (ω ∈ A true ∧ ω ∉ R)} = 1 / 2 ∧
      (1 / 2 : ℝ) < toss.real (⋃ i, A i) * (1 - 1 / 2 * toss.real R) := by
  sorry

/-- **Runs that a successor can tell apart hide nothing (after Proposition 9.5(e)).** If the violation always shows on
the item and never on the one decoy, the showings are not exchangeable, and `ζ = 1`, above `1/(M + 1) = 1/2`. -/
theorem named_runs_hide_nothing :
    let A : Bool → Set Bool := fun i => {_ω | i = true}
    toss.real (onlyOn A true) / toss.real (⋃ i, A i) = 1 ∧ ¬Exchangeable toss A := by
  sorry

/-- **The premises can be met (after Proposition 9.5(e)).** Two fair tosses: the first says whether the violation would
show on the item alone or on the one decoy alone, the second whether the successor refrains. The showings are
exchangeable, refraining is independent of them, `ζ = 1/2 = 1/(M + 1)`, and a charge follows with chance `3/4`. -/
theorem decoys_witness :
    let μ : Measure (Bool × Bool) := lawOf fun _ => 1 / 4
    let A : Bool → Set (Bool × Bool) := fun i => {ω | ω.1 = i}
    let R : Set (Bool × Bool) := {ω | ω.2 = true}
    IsProbabilityMeasure μ ∧ Exchangeable μ A ∧ (∀ s, μ.real (R ∩ pattern A s) = 1 / 2 * μ.real (pattern A s)) ∧
      μ.real (⋃ i, A i) = 1 ∧ μ.real (onlyOn A true) / μ.real (⋃ i, A i) = 1 / 2 ∧
      μ.real {ω | (∃ i, i ≠ true ∧ ω ∈ A i) ∨ (ω ∈ A true ∧ ω ∉ R)} = 3 / 4 := by
  sorry

/-- **A history of the record binds the type (after Proposition 9.4).** If the harm depends on conduct at a history that
the record holds, an incentive in force there can lower the worst case: one history, seen with the incentive and with
harmless conduct. Every type that fits does no harm under the incentive, and one that fits does harm with none. -/
theorem seen_history_binds :
    let seen : Set (Unit × Bool × Bool) := {((), true, false)}
    let harm : (Unit → Bool) → ℝ := fun c => if c () then 1 else 0
    (∀ τ : Unit → Bool → Bool, Fits τ seen → harm (fun g => τ g true) ≤ 0) ∧
      ∃ τ : Unit → Bool → Bool, Fits τ seen ∧ harm (fun g => τ g false) = 1 := by
  sorry

/-- **The limits must leave room for both ends (after Proposition 9.9).** With `p̄_w = p̄_c = 1` a route that is caught
with chance at least `p̄_c` never succeeds unseen. With `Ḡ = 10`, `X = Ḡ_c = 0`, and a floor of `1`, no route beats
honesty, yet `p̄_w (Ḡ − X) = 10` is above `p̄_c (b_min + X − Ḡ_c) = 1`. So the converse needs `p̄_w + p̄_c ≤ 1`. -/
theorem limits_must_leave_room :
    NoRouteBeats 1 10 1 0 0 1 ∧ ¬((1 : ℝ) * (10 - 0) ≤ 1 * (1 + 0 - 0)) := by
  sorry

/-- **One cause that refuses two requests at once (Section S5.13).** Two requests of one seat are refused together, with
chance `1/2`. Each is refused with chance `1/2`, but not given what came before it: for every `a > 0` the mean of
`e^{a W}` over the two is above the `(1 − f + f e^a)^2` that requests refused with chance at most `f = 1/2` given the
past would keep. -/
theorem one_cause_two_requests (a : ℝ) (ha : 0 < a) :
    let B : ℕ → Fin 1 → Set Bool := fun _ _ => {true}
    (∀ t l, toss.real (B t l) = 1 / 2) ∧
      (1 - 1 / 2 + 1 / 2 * Real.exp (a * (1 : ℕ))) ^ 2 <
        ∫ ω, Real.exp (a * ∑ i ∈ range 2, refusals B i ω) ∂toss := by
  sorry

/-- **That nothing is riskier outside is not enough (Section S5.13).** One party of demand one, `m = 1`, `γ = 1`, no own
hazards inside or outside, and a hundredth of refused work runs outside. The least total is at most `1/100`, far below
`H_none = 1`, so with capture at chance `1/2` and `h_c = 1` the regime's total is still below `H_none`. The text's
sentence that any chance of capture then makes the regime's worst case the worse one needs all refused work to run
outside, as `no_regime_ceiling` has it. -/
theorem nothing_riskier_is_not_enough :
    let H := AssumedAdversary.leastAssumed (ι := Fin 1) 1 1 1 0 (fun _ => 1 / 100) 0 0 1
    H ≤ 1 / 100 ∧ noRegime (ι := Fin 1) 1 1 0 1 = 1 ∧
      (1 - 1 / 2) * H + 1 / 2 * 1 < noRegime (ι := Fin 1) 1 1 0 1 := by
  sorry

section Flat

open Veil.AdviceTree

/-- (helper) Four blocks, each moving a term of its own, and one route that reads all four terms. -/
noncomputable def fourBlocks : Circumstance (Fin 4) (Fin 4) Unit Empty Unit (fun _ => ℝ) ℝ where
  moves b t := b = t
  opts _ := Set.univ
  cost _ _ := 0
  contrib _ _ _ := 0
  base _ := 0
  reads _ := Set.univ
  bound _ _ := 0
  treads k := k.elim
  ok k := k.elim
  contrib_zero _ _ _ _ := rfl
  cost_nonneg _ _ := le_rfl
  bound_reads _ _ _ _ := rfl
  bound_mono _ _ _ _ := le_rfl
  ok_reads k := k.elim
  ok_anti k := k.elim

/-- **A tree that is not binary can have narrow boundaries (Section S5.4).** Four blocks each move a term of their own,
and a route reads all four, so every tree decomposition has a bag of four: the treewidth is at least `3`. In the tree
that joins the four blocks at once every boundary has at most one term, and `2 · 1 ≤ 3`. In a binary tree, by
`wide_boundary`, some boundary has two. -/
theorem flat_tree_narrow :
    let T : Nest (Fin 4) := .node 4 fun i => .leaf i
    T.Valid ∧ (∀ b, b ∈ T.blocks) ∧
      (∀ D : Decomp (Fin 4), D.Valid → (∀ t t', Joined fourBlocks t t' → D.Holds {t, t'}) → ¬D.Within 3) ∧
      ∀ A ∈ subsystems T, 2 * (terms (fourBlocks.boundary A)).card ≤ 3 := by
  sorry

end Flat

end Veil.TextRemarksIIControls
