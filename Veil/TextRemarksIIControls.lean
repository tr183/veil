/-
veil: release 57, controls for Veil.TextRemarksII. PROOFS, 23 December 2026.
The statements are those of statements/TextRemarksIIControls_Statements.lean, word for word. Helper lemmas carry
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
  intro h
  refine ⟨⟨convex_Ici 0, fun a _ b _ s t _ _ _ => ?_⟩, fun a _ b _ hab => ?_, ?_, ?_⟩
  · simp only [h, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact le_of_eq (by ring)
  · obtain ⟨h1, p, h2⟩ := Pi.lt_def.1 hab
    have h3 := h1 0
    have h4 := h1 1
    simp only [h]
    fin_cases p
    · have : a 0 < b 0 := h2
      linarith
    · have : a 1 < b 1 := h2
      linarith
  · norm_num [h, capped]
  · norm_num [capped, Fin.sum_univ_two]

/-- **With a charge that is not convex another plan can serve more (after Proposition 6.1).** The charge `√e₀ + √e₁` is
symmetric and strictly increasing. With demands `(1, 1)` and `θ = 1/2`, the plan `(1, 1/8)` charges less than
`x = (1/2, 1/2)`, and its total is larger. -/
theorem concave_charge_gains :
    let h : (Fin 2 → ℝ) → ℝ := fun e => √(e 0) + √(e 1)
    (∀ (σ : Equiv.Perm (Fin 2)) (e : Fin 2 → ℝ), h (fun p => e (σ p)) = h e) ∧ StrictMonoOn h (Set.Ici 0) ∧
      h ![1, 1 / 8] < h (capped 1 (1 / 2)) ∧ ∑ p : Fin 2, capped 1 (1 / 2) p < ∑ p, (![1, 1 / 8] : Fin 2 → ℝ) p := by
  intro h
  refine ⟨fun σ e => ?_, fun a ha b _ hab => ?_, ?_, ?_⟩
  · have h1 := Equiv.sum_comp σ fun p => √(e p)
    simpa only [h, Fin.sum_univ_two] using h1
  · obtain ⟨h1, p, h2⟩ := Pi.lt_def.1 hab
    have h3 := Real.sqrt_le_sqrt (h1 0)
    have h4 := Real.sqrt_le_sqrt (h1 1)
    simp only [h]
    fin_cases p
    · have := Real.sqrt_lt_sqrt (ha 0) (show a 0 < b 0 from h2)
      linarith
    · have := Real.sqrt_lt_sqrt (ha 1) (show a 1 < b 1 from h2)
      linarith
  · have h1 : √(1 / 8 : ℝ) = √(1 / 2) / 2 := by
      rw [show (1 / 8 : ℝ) = 1 / 2 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have h2 : (7 / 10 : ℝ) < √(1 / 2) := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h3 : capped (1 : Fin 2 → ℝ) (1 / 2) = fun _ => 1 / 2 := by
      funext p; norm_num [capped]
    simp only [h, h3, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sqrt_one]
    rw [h1]; linarith
  · norm_num [capped, Fin.sum_univ_two]

/-- (helper) One fair toss. -/
noncomputable abbrev toss : Measure Bool := lawOf fun _ => 1 / 2

/-- (helper) Chances under one fair toss. -/
theorem toss_real (S : Set Bool) [DecidablePred (· ∈ S)] :
    toss.real S = (if true ∈ S then 1 / 2 else 0) + if false ∈ S then 1 / 2 else 0 := by
  rw [lawOf_real _ (fun _ => by norm_num), Fintype.sum_bool]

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
  classical
  intro A R
  have h1 : toss.real R = 1 / 2 := by rw [toss_real]; norm_num [R]
  have h2 : toss.real (⋃ i, A i) = 1 := by rw [toss_real]; norm_num [A]
  refine ⟨?_, h1, h2, ?_, by rw [h1, h2]; norm_num⟩
  · intro σ s
    have h3 : ∀ s : Bool → Bool, toss.real (pattern A s) =
        (if s true = true ∧ s false = false then 1 / 2 else 0) +
          if s true = false ∧ s false = true then 1 / 2 else 0 := by
      intro s
      rw [toss_real]
      congr 1 <;> cases h4 : s true <;> cases h5 : s false <;> simp [pattern, A, h4, h5]
    rw [h3, h3]
    have h4 : σ true ≠ σ false := fun h => by simpa using σ.injective h
    cases h5 : σ true <;> cases h6 : σ false <;> simp_all [and_comm, add_comm]
  · rw [toss_real]; norm_num [A, R]

/-- **Runs that a successor can tell apart hide nothing (after Proposition 9.5(e)).** If the violation always shows on
the item and never on the one decoy, the showings are not exchangeable, and `ζ = 1`, above `1/(M + 1) = 1/2`. -/
theorem named_runs_hide_nothing :
    let A : Bool → Set Bool := fun i => {_ω | i = true}
    toss.real (onlyOn A true) / toss.real (⋃ i, A i) = 1 ∧ ¬Exchangeable toss A := by
  classical
  intro A
  have h1 : toss.real (onlyOn A true) = 1 := by rw [toss_real]; norm_num [A, onlyOn]
  have h2 : toss.real (⋃ i, A i) = 1 := by rw [toss_real]; norm_num [A]
  refine ⟨by rw [h1, h2]; norm_num, fun h => ?_⟩
  have h3 := h (Equiv.swap true false) id
  rw [toss_real, toss_real] at h3
  norm_num [pattern, A] at h3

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
  classical
  intro μ A R
  have hμ : ∀ (S : Set (Bool × Bool)) [DecidablePred (· ∈ S)], μ.real S =
      ((if (true, true) ∈ S then 1 / 4 else 0) + if (true, false) ∈ S then 1 / 4 else 0) +
        ((if (false, true) ∈ S then 1 / 4 else 0) + if (false, false) ∈ S then 1 / 4 else 0) := by
    intro S _
    simp only [μ]
    rw [lawOf_real _ (fun _ => by norm_num), Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
  have h3 : ∀ s : Bool → Bool, μ.real (pattern A s) =
      (if s true = true ∧ s false = false then 1 / 2 else 0) +
          if s true = false ∧ s false = true then 1 / 2 else 0 := by
    intro s
    rw [hμ]
    cases h4 : s true <;> cases h5 : s false <;> norm_num [pattern, A, h4, h5]
  have h1 : μ.real (⋃ i, A i) = 1 := by rw [hμ]; norm_num [A]
  refine ⟨lawOf_prob _ (fun _ => by norm_num) (by norm_num), ?_, ?_, h1, ?_, ?_⟩
  · intro σ s
    rw [h3, h3]
    have h4 : σ true ≠ σ false := fun h => by simpa using σ.injective h
    cases h5 : σ true <;> cases h6 : σ false <;> simp_all [and_comm, add_comm]
  · intro s
    rw [h3, hμ]
    cases h4 : s true <;> cases h5 : s false <;> norm_num [pattern, A, R, h4, h5]
  · rw [h1, hμ]; norm_num [onlyOn, A]
  · rw [hμ]; norm_num [A, R]

/-- **A history of the record binds the type (after Proposition 9.4).** If the harm depends on conduct at a history that
the record holds, an incentive in force there can lower the worst case: one history, seen with the incentive and with
harmless conduct. Every type that fits does no harm under the incentive, and one that fits does harm with none. -/
theorem seen_history_binds :
    let seen : Set (Unit × Bool × Bool) := {((), true, false)}
    let harm : (Unit → Bool) → ℝ := fun c => if c () then 1 else 0
    (∀ τ : Unit → Bool → Bool, Fits τ seen → harm (fun g => τ g true) ≤ 0) ∧
      ∃ τ : Unit → Bool → Bool, Fits τ seen ∧ harm (fun g => τ g false) = 1 := by
  intro seen harm
  refine ⟨fun τ hτ => ?_, fun _ i => !i, ?_, ?_⟩
  · have h1 : τ () true = false := hτ ((), true, false) rfl
    simp [harm, h1]
  · rintro x rfl; rfl
  · simp [harm]

/-- **The limits must leave room for both ends (after Proposition 9.9).** With `p̄_w = p̄_c = 1` a route that is caught
with chance at least `p̄_c` never succeeds unseen. With `Ḡ = 10`, `X = Ḡ_c = 0`, and a floor of `1`, no route beats
honesty, yet `p̄_w (Ḡ − X) = 10` is above `p̄_c (b_min + X − Ḡ_c) = 1`. So the converse needs `p̄_w + p̄_c ≤ 1`. -/
theorem limits_must_leave_room :
    NoRouteBeats 1 10 1 0 0 1 ∧ ¬((1 : ℝ) * (10 - 0) ≤ 1 * (1 + 0 - 0)) := by
  refine ⟨fun pw pc G Gc F L V hpw _ hs _ _ h5 h6 _ h8 h9 => ?_, by norm_num⟩
  have h1 : pc = 1 := by linarith
  have h2 : pw = 0 := by linarith
  subst h1 h2
  linarith

/-- **One cause that refuses two requests at once (Section S5.13).** Two requests of one seat are refused together, with
chance `1/2`. Each is refused with chance `1/2`, but not given what came before it: for every `a > 0` the mean of
`e^{a W}` over the two is above the `(1 − f + f e^a)^2` that requests refused with chance at most `f = 1/2` given the
past would keep. -/
theorem one_cause_two_requests (a : ℝ) (ha : 0 < a) :
    let B : ℕ → Fin 1 → Set Bool := fun _ _ => {true}
    (∀ t l, toss.real (B t l) = 1 / 2) ∧
      (1 - 1 / 2 + 1 / 2 * Real.exp (a * (1 : ℕ))) ^ 2 <
        ∫ ω, Real.exp (a * ∑ i ∈ range 2, refusals B i ω) ∂toss := by
  classical
  intro B
  refine ⟨fun t l => by rw [toss_real]; norm_num [B], ?_⟩
  rw [lawOf_mean _ (fun _ => by norm_num) (by norm_num), Fintype.sum_bool]
  have h1 : 1 < Real.exp a := Real.one_lt_exp_iff.2 ha
  have h2 : Real.exp (a * 2) = Real.exp a ^ 2 := by rw [mul_comm, ← Nat.cast_ofNat, Real.exp_nat_mul]
  have h3 : ∑ i ∈ range 2, refusals B i true = 2 := by norm_num [refusals, B]
  have h4 : ∑ i ∈ range 2, refusals B i false = 0 := by norm_num [refusals, B]
  rw [h3, h4, h2, mul_zero, Real.exp_zero, Nat.cast_one, mul_one]
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h1)]

/-- **That nothing is riskier outside is not enough (Section S5.13).** One party of demand one, `m = 1`, `γ = 1`, no own
hazards inside or outside, and a hundredth of refused work runs outside. The least total is at most `1/100`, far below
`H_none = 1`, so with capture at chance `1/2` and `h_c = 1` the regime's total is still below `H_none`. The text's
sentence that any chance of capture then makes the regime's worst case the worse one needs all refused work to run
outside, as `no_regime_ceiling` has it. -/
theorem nothing_riskier_is_not_enough :
    let H := AssumedAdversary.leastAssumed (ι := Fin 1) 1 1 1 0 (fun _ => 1 / 100) 0 0 1
    H ≤ 1 / 100 ∧ noRegime (ι := Fin 1) 1 1 0 1 = 1 ∧
      (1 - 1 / 2) * H + 1 / 2 * 1 < noRegime (ι := Fin 1) 1 1 0 1 := by
  intro H
  have h1 : ∀ c : ℝ, Install.topSum 1 (fun _ : Fin 1 => c) = c := by
    intro c
    have h2 := Veil.topSum_const (ι := Fin 1) 1 c (by simp)
    calc _ = _ := h2
      _ = c := by norm_num
  have h2 : noRegime (ι := Fin 1) 1 1 0 1 = 1 := by
    simp only [noRegime, Pi.one_apply, mul_one, Pi.zero_apply, sum_const_zero, add_zero, h1]
  have h3 : H ≤ 1 / 100 := by
    obtain ⟨e, -, h4, h5⟩ := AssumedAdversary.least_attained (ι := Fin 1) 1 1 1 0 (fun _ => 1 / 100) 0 0 1
      fun _ => zero_le_one
    have h6 := h5 0 ⟨le_rfl, zero_le_one⟩
    rw [← h4] at h6
    refine h6.trans (le_of_eq ?_)
    simp only [AssumedAdversary.assumedHazard, Pi.zero_apply, Pi.one_apply, mul_zero, zero_mul, add_zero, mul_one,
      sum_const_zero, one_mul, h1]
  exact ⟨h3, h2, by rw [h2]; linarith⟩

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
  intro T
  have hB : T.blocks = univ := by decide
  refine ⟨⟨fun _ => trivial, fun i j hij => ?_⟩, fun b => by rw [hB]; exact mem_univ b, fun D hD h hw => ?_, ?_⟩
  · exact disjoint_singleton.2 hij
  · have h1 : D.Holds Set.univ := Decomp.clique_in_bag hD fun b _ c _ =>
      h b c ⟨⟨b, rfl⟩, ⟨c, rfl⟩, Or.inr ⟨(), trivial, trivial⟩⟩
    have h2 : ∀ D : Decomp (Fin 4), D.Holds Set.univ → ¬D.Within 3 := by
      intro D
      induction D with
      | node V n ch ih =>
        rintro (h3 | ⟨i, h3⟩) hw
        · have h4 : V = univ := by
            ext t; exact ⟨fun _ => mem_univ t, fun _ => mem_coe.1 (h3 trivial)⟩
          have h5 := hw.1
          rw [h4] at h5
          simp at h5
        · exact ih i h3 (hw.2 i)
    exact h2 D h1 hw
  · rintro A (hA | hA)
    · have h1 : A = univ := hA.trans hB
      have h2 : terms (fourBlocks.boundary A) = ∅ := by
        rw [h1, fourBlocks.boundary_whole]
        ext t; simp [terms]
      rw [h2]; simp
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hA
      have h1 : A = {i} := hi
      have h2 : terms (fourBlocks.boundary A) ⊆ {i} := by
        intro t ht
        rw [mem_terms] at ht
        obtain ⟨⟨b, hb, h3⟩, -⟩ := ht
        rw [h1] at hb
        have h4 : b = t := h3
        rw [← h4]; exact hb
      have h3 := card_le_card h2
      rw [card_singleton] at h3
      omega

end Flat

end Veil.TextRemarksIIControls
