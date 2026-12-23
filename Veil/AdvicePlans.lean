/-
veil: release 55, what the safeguard advice depends on, for the least hazard over plans (Proposition 10.27). PROOFS, 22
December 2026.
The statements are those of statements/AdvicePlans_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.AdvicePlans: what the safeguard advice depends on, for the least hazard over plans

It corrects Proposition 10.27(a) and (b) of version 4, and extends (c); the numbers are version 5's. A configuration
`σ` of safeguards and a plan of work `e` have a hazard `h σ e`. The paper's objective is the least hazard over plans,
`Hstar (h σ)`; a configuration is *advised* when it is feasible and no feasible one has a smaller value.

1. `added_route_changes_advice`, `potency_level_changes_advice`, `advised_not_convex`, `advised_not_convex_chances`:
   exact counterexamples. An own hazard that no safeguard moves changes the advice, so does the level of the one
   potency, and the potencies at which a configuration is advised need not form a convex set.
   `advised_not_convex_worst`: nor at a fixed plan, when a worst case is taken across classes of different potency.
2. `advised_add_const`, `advised_scale_potency`, `favorCone`: at a fixed plan the printed statements hold.
   `advised_Hstar_add_const`, `advised_Hstar_scale`: they hold for the least over plans when what no potency multiplies
   is the same at every configuration and every plan. `advised_iff_mem_pairCone`: the potencies at which a
   configuration is advised are then a union of convex cones, one for each plan.
3. `regret_pair`, `regret_Hstar`, `regret_potency`: the bound on what wrong inputs cost, for the least over plans and
   for the plan computed with the advice. `regret_attained`, `regret_level_attained`: it is attained, the second by one
   class of harm whose level alone is overstated. `regret_needs_one`: the premise `K̲ ≤ 1 ≤ K̄` is needed.
-/

open Finset

namespace Veil.AdvicePlans

variable {S E κ : Type*}

/-! ### Definitions -/

/-- The least hazard over plans, `H*`. -/
noncomputable def Hstar (g : E → ℝ) : ℝ := ⨅ e, g e

/-- Some plan has the least hazard. -/
def HasLeast (g : E → ℝ) : Prop := ∃ e₀, ∀ e, g e₀ ≤ g e

/-- `σ` is advised: it is feasible, and no feasible configuration has a smaller value. -/
def Advised (F : Finset S) (Φ : S → ℝ) (σ : S) : Prop := σ ∈ F ∧ ∀ τ ∈ F, Φ σ ≤ Φ τ

/-- With finitely many plans some plan is least. -/
theorem hasLeast_of_finite [Finite E] [Nonempty E] (g : E → ℝ) : HasLeast g := by
  exact Finite.exists_min g

/-- With a compact set of plans and a continuous hazard some plan is least. -/
theorem hasLeast_of_compact [TopologicalSpace E] [CompactSpace E] [Nonempty E] {g : E → ℝ} (hg : Continuous g) :
    HasLeast g := by
  obtain ⟨e₀, -, h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  exact ⟨e₀, fun e => h (Set.mem_univ e)⟩

/-- Some feasible configuration is advised. -/
theorem exists_advised {F : Finset S} (hF : F.Nonempty) (Φ : S → ℝ) : ∃ σ, Advised F Φ σ := by
  obtain ⟨σ, hσ, h⟩ := F.exists_min_image Φ hF
  exact ⟨σ, hσ, h⟩

/-- (helper) -/
theorem HasLeast.le {g : E → ℝ} (hg : HasLeast g) (e : E) : Hstar g ≤ g e := by
  obtain ⟨e₀, h⟩ := hg
  exact ciInf_le ⟨g e₀, by rintro _ ⟨x, rfl⟩; exact h x⟩ e

/-- (helper) A least plan has the least hazard. -/
theorem Hstar_eq {g : E → ℝ} {e₀ : E} (h : ∀ e, g e₀ ≤ g e) : Hstar g = g e₀ := by
  have : Nonempty E := ⟨e₀⟩
  exact le_antisymm (HasLeast.le ⟨e₀, h⟩ e₀) (le_ciInf h)

/-- **The advice on `H*` is the advice on pairs.** `σ` is advised for the least hazard over plans exactly when, with
some plan `e`, it has the least hazard of all pairs of a feasible configuration and a plan. -/
theorem advised_iff_pair {F : Finset S} {h : S → E → ℝ} (hl : ∀ τ ∈ F, HasLeast (h τ)) (σ : S) :
    Advised F (fun τ => Hstar (h τ)) σ ↔ σ ∈ F ∧ ∃ e, ∀ τ ∈ F, ∀ e', h σ e ≤ h τ e' := by
  constructor
  · rintro ⟨hσ, hadv⟩
    obtain ⟨e, he⟩ := hl σ hσ
    refine ⟨hσ, e, fun τ hτ e' => ?_⟩
    calc h σ e = Hstar (h σ) := (Hstar_eq he).symm
      _ ≤ Hstar (h τ) := hadv τ hτ
      _ ≤ h τ e' := (hl τ hτ).le e'
  · rintro ⟨hσ, e, he⟩
    refine ⟨hσ, fun τ hτ => ?_⟩
    obtain ⟨e', he'⟩ := hl τ hτ
    calc Hstar (h σ) ≤ h σ e := (hl σ hσ).le e
      _ ≤ h τ e' := he τ hτ e'
      _ = Hstar (h τ) := (Hstar_eq he').symm

/-! ### 1. Counterexamples -/

/-- The plans of one party with unit demand: the share `e ∈ [0, 1]` of its work that is served. -/
abbrev Share : Type := Set.Icc (0 : ℝ) 1

/-- The hazard `H_λ(e)` of Proposition 10.7 for one party with unit demand, held by the adversary (`m = 1`): potency
`γ`, escape bound `ι`, outside rate `l`, own hazard `u` per unit served and `uo` per unit run elsewhere. -/
def roundHazard (γ ι l u uo : ℝ) (e : Share) : ℝ :=
  γ * (ι * e + l * (1 - e)) + (u * e + l * uo * (1 - e))

/-- (helper) The least of an affine function of the share is at one of the ends. -/
theorem Hstar_affine (a b : ℝ) (g : Share → ℝ) (hg : ∀ e : Share, g e = a * e + b * (1 - e)) :
    Hstar g = min a b := by
  have h : ∀ e : Share, min a b ≤ g e := by
    intro e
    rw [hg]
    have h0 : (0 : ℝ) ≤ e := e.2.1
    have h1 : (0 : ℝ) ≤ 1 - e := by linarith [e.2.2]
    nlinarith [mul_le_mul_of_nonneg_right (min_le_left a b) h0, mul_le_mul_of_nonneg_right (min_le_right a b) h1]
  have hb : BddBelow (Set.range g) := ⟨min a b, by rintro _ ⟨e, rfl⟩; exact h e⟩
  refine le_antisymm (le_min ?_ ?_) (le_ciInf h)
  · refine (ciInf_le hb ⟨1, by norm_num, le_rfl⟩).trans (le_of_eq ?_)
    rw [hg]; simp
  · refine (ciInf_le hb ⟨0, le_rfl, by norm_num⟩).trans (le_of_eq ?_)
    rw [hg]; simp

/-- (helper) The least hazard of one party: serve all or refuse all. -/
theorem Hstar_round (γ ι l u uo : ℝ) : Hstar (roundHazard γ ι l u uo) = min (γ * ι + u) (l * (γ + uo)) := by
  exact Hstar_affine _ _ _ fun e => by unfold roundHazard; ring

/-- (helper) With two configurations, one that is strictly better is the only one advised. -/
theorem advised_bool {Φ : Bool → ℝ} {b : Bool} (h : Φ b < Φ (!b)) (σ : Bool) :
    Advised univ Φ σ ↔ σ = b := by
  constructor
  · rintro ⟨-, hσ⟩
    by_contra hne
    have h1 : σ = !b := by cases σ <;> cases b <;> simp_all
    have := hσ b (mem_univ b)
    rw [h1] at this
    linarith
  · rintro rfl
    refine ⟨mem_univ _, fun τ _ => ?_⟩
    have hτ : τ = σ ∨ τ = !σ := by cases τ <;> cases σ <;> simp
    rcases hτ with rfl | rfl
    · exact le_rfl
    · exact h.le

/-- The escape bounds of the two configurations: checks (`true`) at `1/10` and coverage (`false`) at `3/20`. -/
noncomputable def exIota (σ : Bool) : ℝ := if σ then 1 / 10 else 3 / 20

/-- Their outside rates: `3/10` and `1/5`. -/
noncomputable def exLam (σ : Bool) : ℝ := if σ then 3 / 10 else 1 / 5

/-- **A route that no safeguard moves changes the advice (against Proposition 10.27(a)).** One party, unit demand,
potency 1. With no own hazard the first configuration is the one advised. Add an own hazard of `3/20` on each unit
served, the same in both configurations at every plan: the second is the one advised. -/
theorem added_route_changes_advice :
    (∀ σ, Advised univ (fun τ => Hstar (roundHazard 1 (exIota τ) (exLam τ) 0 0)) σ ↔ σ = true) ∧
    (∀ σ, Advised univ (fun τ => Hstar (fun e : Share =>
        roundHazard 1 (exIota τ) (exLam τ) 0 0 e + 3 / 20 * (e : ℝ))) σ ↔ σ = false) := by
  constructor
  · refine advised_bool ?_
    simp only [Hstar_round, exIota, exLam]
    norm_num
  · have h1 : ∀ τ, Hstar (fun e : Share => roundHazard 1 (exIota τ) (exLam τ) 0 0 e + 3 / 20 * (e : ℝ)) =
        min (exIota τ + 3 / 20) (exLam τ) := fun τ =>
      Hstar_affine _ _ _ fun e => by unfold roundHazard; ring
    simp only [h1]
    refine advised_bool ?_
    simp only [exIota, exLam]
    norm_num

/-- **The level of potency changes the advice (against Proposition 10.27(b), one class).** With the own hazard `3/20`
in both configurations, the second is advised at potency `1` and the first at potency `2`. -/
theorem potency_level_changes_advice :
    (∀ σ, Advised univ (fun τ => Hstar (roundHazard 1 (exIota τ) (exLam τ) (3 / 20) 0)) σ ↔ σ = false) ∧
    (∀ σ, Advised univ (fun τ => Hstar (roundHazard 2 (exIota τ) (exLam τ) (3 / 20) 0)) σ ↔ σ = true) := by
  constructor <;> refine advised_bool ?_ <;> simp only [Hstar_round, exIota, exLam] <;> norm_num

/-- **The same with potencies that are chances.** With the own hazard `3/40` in both configurations, the second is
advised at potency `1/2` and the first at potency `1`. -/
theorem potency_level_changes_advice_chances :
    (∀ σ, Advised univ (fun τ => Hstar (roundHazard (1 / 2) (exIota τ) (exLam τ) (3 / 40) 0)) σ ↔ σ = false) ∧
    (∀ σ, Advised univ (fun τ => Hstar (roundHazard 1 (exIota τ) (exLam τ) (3 / 40) 0)) σ ↔ σ = true) := by
  constructor <;> refine advised_bool ?_ <;> simp only [Hstar_round, exIota, exLam] <;> norm_num

/-- **In a class counted by its worst route, an added route can make a tie.** Routes at `1/2` and `1/4` differ; with a
route at `1` that no safeguard moves in the same class they do not. -/
theorem added_route_in_class_ties : (1 / 4 : ℝ) < 1 / 2 ∧ max (1 / 4 : ℝ) 1 = max (1 / 2) 1 := by
  norm_num

/-- (helper) The least of two plans. -/
theorem Hstar_bool (g : Bool → ℝ) : Hstar g = min (g true) (g false) := by
  have h : ∀ e, min (g true) (g false) ≤ g e := by
    intro e; cases e
    · exact min_le_right _ _
    · exact min_le_left _ _
  have hb : BddBelow (Set.range g) := ⟨_, by rintro _ ⟨e, rfl⟩; exact h e⟩
  exact le_antisymm (le_min (ciInf_le hb _) (ciInf_le hb _)) (le_ciInf h)

/-- Two classes of harm, two plans. The first configuration has hazard `2 γ₁` at one plan and `2 γ₂` at the other; the
second has `(9/10)(γ₁ + γ₂)` at both. -/
noncomputable def coneHazard (γ : Fin 2 → ℝ) (σ : Bool) (e : Bool) : ℝ :=
  if σ then (if e then 2 * γ 0 else 2 * γ 1) else 9 / 10 * (γ 0 + γ 1)

/-- Every part of this hazard carries a potency: it is homogeneous of degree one in them. -/
theorem coneHazard_smul (r : ℝ) (γ : Fin 2 → ℝ) (σ e : Bool) :
    coneHazard (r • γ) σ e = r * coneHazard γ σ e := by
  cases σ <;> cases e <;> simp [coneHazard] <;> ring

/-- (helper) A set that holds two points and not their midpoint is not convex. -/
theorem not_convex_of_midpoint {V : Set (Fin 2 → ℝ)} {x y : Fin 2 → ℝ} (hx : x ∈ V) (hy : y ∈ V)
    (hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∉ V) : ¬ Convex ℝ V := by
  exact fun hV =>
    hm (hV hx hy (by norm_num) (by norm_num) (by norm_num))

/-- **The potencies at which a configuration is advised need not form a convex cone (against Proposition 10.27(b)).**
The first configuration is the one advised at `(1, 1/2)` and at `(1/2, 1)`, and the second at the midpoint
`(3/4, 3/4)`. Every part of the hazard carries a potency (`coneHazard_smul`). -/
theorem advised_not_convex :
    (∀ σ, Advised univ (fun τ => Hstar (coneHazard ![1, 1 / 2] τ)) σ ↔ σ = true) ∧
    (∀ σ, Advised univ (fun τ => Hstar (coneHazard ![1 / 2, 1] τ)) σ ↔ σ = true) ∧
    (∀ σ, Advised univ (fun τ => Hstar (coneHazard ![3 / 4, 3 / 4] τ)) σ ↔ σ = false) ∧
    ¬ Convex ℝ {γ : Fin 2 → ℝ | (∀ i, 0 < γ i) ∧ Advised univ (fun τ => Hstar (coneHazard γ τ)) true} := by
  have h1 : ∀ σ, Advised univ (fun τ => Hstar (coneHazard ![1, 1 / 2] τ)) σ ↔ σ = true := by
    refine advised_bool ?_
    simp only [Hstar_bool, coneHazard]
    norm_num
  have h2 : ∀ σ, Advised univ (fun τ => Hstar (coneHazard ![1 / 2, 1] τ)) σ ↔ σ = true := by
    refine advised_bool ?_
    simp only [Hstar_bool, coneHazard]
    norm_num
  have h3 : ∀ σ, Advised univ (fun τ => Hstar (coneHazard ![3 / 4, 3 / 4] τ)) σ ↔ σ = false := by
    refine advised_bool ?_
    simp only [Hstar_bool, coneHazard]
    norm_num
  refine ⟨h1, h2, h3, not_convex_of_midpoint (x := ![1, 1 / 2]) (y := ![1 / 2, 1]) ?_ ?_ ?_⟩
  · exact ⟨by intro i; fin_cases i <;> norm_num, (h1 true).2 rfl⟩
  · exact ⟨by intro i; fin_cases i <;> norm_num, (h2 true).2 rfl⟩
  · have hm : (1 / 2 : ℝ) • (![1, 1 / 2] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![1 / 2, 1] = ![3 / 4, 3 / 4] := by
      ext i; fin_cases i <;> norm_num
    rw [hm]
    rintro ⟨-, h⟩
    exact Bool.false_ne_true ((h3 true).1 h).symm

/-- The same with the escape bounds and outside rates of Proposition 10.7, all chances at most `1`: one unit of one
party's work carries both classes of harm. The first configuration has escape bounds `(1/5, 0)` and outside rates
`(0, 1/5)`; the second has `9/100` throughout. -/
noncomputable def coneRound (γ : Fin 2 → ℝ) (σ : Bool) (e : Share) : ℝ :=
  if σ then γ 0 * (1 / 5 * e + 0 * (1 - e)) + γ 1 * (0 * e + 1 / 5 * (1 - e))
  else γ 0 * (9 / 100 * e + 9 / 100 * (1 - e)) + γ 1 * (9 / 100 * e + 9 / 100 * (1 - e))

/-- **The same failure of convexity in the terms of Proposition 10.7,** with a continuum of plans. -/
theorem advised_not_convex_chances :
    (∀ σ, Advised univ (fun τ => Hstar (coneRound ![1, 1 / 2] τ)) σ ↔ σ = true) ∧
    (∀ σ, Advised univ (fun τ => Hstar (coneRound ![1 / 2, 1] τ)) σ ↔ σ = true) ∧
    (∀ σ, Advised univ (fun τ => Hstar (coneRound ![3 / 4, 3 / 4] τ)) σ ↔ σ = false) ∧
    ¬ Convex ℝ {γ : Fin 2 → ℝ | (∀ i, 0 < γ i) ∧ Advised univ (fun τ => Hstar (coneRound γ τ)) true} := by
  have hX : ∀ γ : Fin 2 → ℝ, Hstar (coneRound γ true) = min (γ 0 / 5) (γ 1 / 5) := fun γ =>
    Hstar_affine _ _ _ fun e => by simp only [coneRound, ite_true]; ring
  have hY : ∀ γ : Fin 2 → ℝ, Hstar (coneRound γ false) =
      min (9 / 100 * (γ 0 + γ 1)) (9 / 100 * (γ 0 + γ 1)) := fun γ =>
    Hstar_affine _ _ _ fun e => by simp only [coneRound, Bool.false_eq_true, ite_false]; ring
  have h1 : ∀ σ, Advised univ (fun τ => Hstar (coneRound ![1, 1 / 2] τ)) σ ↔ σ = true := by
    refine advised_bool ?_
    simp only [Bool.not_true, hX, hY]
    norm_num
  have h2 : ∀ σ, Advised univ (fun τ => Hstar (coneRound ![1 / 2, 1] τ)) σ ↔ σ = true := by
    refine advised_bool ?_
    simp only [Bool.not_true, hX, hY]
    norm_num
  have h3 : ∀ σ, Advised univ (fun τ => Hstar (coneRound ![3 / 4, 3 / 4] τ)) σ ↔ σ = false := by
    refine advised_bool ?_
    simp only [Bool.not_false, hX, hY]
    norm_num
  refine ⟨h1, h2, h3, not_convex_of_midpoint (x := ![1, 1 / 2]) (y := ![1 / 2, 1]) ?_ ?_ ?_⟩
  · exact ⟨by intro i; fin_cases i <;> norm_num, (h1 true).2 rfl⟩
  · exact ⟨by intro i; fin_cases i <;> norm_num, (h2 true).2 rfl⟩
  · have hm : (1 / 2 : ℝ) • (![1, 1 / 2] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![1 / 2, 1] = ![3 / 4, 3 / 4] := by
      ext i; fin_cases i <;> norm_num
    rw [hm]
    rintro ⟨-, h⟩
    exact Bool.false_ne_true ((h3 true).1 h).symm

/-- **At a fixed plan, a worst case taken across classes with different potencies breaks convexity too.** The first
value is the larger of `γ₁` and `γ₂`, as when the adversary holds one of two parties that carry one class each; the
second is `(4/5)(γ₁ + γ₂)`. The second is advised at `(1, 1/5)` and `(1/5, 1)`, and not at the midpoint. So the cone
needs a hazard that is a sum `∑ γ_i Φ_i` at each plan. -/
theorem advised_not_convex_worst :
    ¬ Convex ℝ {γ : Fin 2 → ℝ | (∀ i, 0 < γ i) ∧
      Advised univ (fun σ : Bool => if σ then max (γ 0) (γ 1) else 4 / 5 * (γ 0 + γ 1)) false} := by
  refine not_convex_of_midpoint (x := ![1, 1 / 5]) (y := ![1 / 5, 1]) ?_ ?_ ?_
  · refine ⟨by intro i; fin_cases i <;> norm_num, (advised_bool (b := false) ?_ false).2 rfl⟩
    norm_num
  · refine ⟨by intro i; fin_cases i <;> norm_num, (advised_bool (b := false) ?_ false).2 rfl⟩
    norm_num
  · have hm : (1 / 2 : ℝ) • (![1, 1 / 5] : Fin 2 → ℝ) + (1 / 2 : ℝ) • ![1 / 5, 1] = ![3 / 5, 3 / 5] := by
      ext i; fin_cases i <;> norm_num
    rw [hm]
    rintro ⟨-, -, h⟩
    have := h true (mem_univ _)
    norm_num at this

/-! ### 2. What is true -/

/-- **A strictly increasing function of the value changes nothing,** whatever the value is, `H*` included. -/
theorem advised_strictMono (F : Finset S) (Φ : S → ℝ) {f : ℝ → ℝ} (hf : StrictMono f) (σ : S) :
    Advised F (fun τ => f (Φ τ)) σ ↔ Advised F Φ σ := by
  simp only [Advised, hf.le_iff_le]

/-- **(i) An added constant changes nothing** for a value that is one sum, such as the hazard at a fixed plan. -/
theorem advised_add_const (F : Finset S) (Φ : S → ℝ) (c : ℝ) (σ : S) :
    Advised F (fun τ => Φ τ + c) σ ↔ Advised F Φ σ := by
  exact advised_strictMono F Φ (f := fun x => x + c) (fun _ _ h => by simpa using h) σ

/-- **(i) A positive factor changes nothing.** For `H*` too: `Hstar (r h) = r Hstar h` (`Hstar_smul`). -/
theorem advised_mul (F : Finset S) (Φ : S → ℝ) {r : ℝ} (hr : 0 < r) (σ : S) :
    Advised F (fun τ => r * Φ τ) σ ↔ Advised F Φ σ := by
  exact advised_strictMono F Φ (f := fun x => r * x) (fun _ _ h => mul_lt_mul_of_pos_left h hr) σ

/-- **(i) At a fixed plan the advice reads the potencies only through their ratios.** The bound is
`∑ γ_i Φ_i(σ) + c`, with `c` the same for every configuration. With one class, the advice is the same at every level
of its potency. -/
theorem advised_scale_potency [Fintype κ] (F : Finset S) (Φ : κ → S → ℝ) (γ : κ → ℝ) (c : ℝ) {r : ℝ} (hr : 0 < r)
    (σ : S) :
    Advised F (fun τ => ∑ i, (r • γ) i * Φ i τ + c) σ ↔ Advised F (fun τ => ∑ i, γ i * Φ i τ + c) σ := by
  rw [advised_add_const, advised_add_const]
  have h : ∀ τ, ∑ i, (r • γ) i * Φ i τ = r * ∑ i, γ i * Φ i τ := by
    intro τ
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [h]
  exact advised_mul F _ hr σ

/-- **(i) At a fixed plan the potencies that favor `σ` form a convex cone.** -/
def favorCone [Fintype κ] (F : Finset S) (Φ : κ → S → ℝ) (σ : S) : ConvexCone ℝ (κ → ℝ) where
  carrier := {γ | (∀ i, 0 < γ i) ∧ ∀ τ ∈ F, ∑ i, γ i * Φ i σ ≤ ∑ i, γ i * Φ i τ}
  smul_mem' := by
    rintro r hr γ ⟨hγ, h⟩
    refine ⟨fun i => mul_pos hr (hγ i), fun τ hτ => ?_⟩
    have := mul_le_mul_of_nonneg_left (h τ hτ) hr.le
    simpa only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc] using this
  add_mem' := by
    rintro γ ⟨hγ, h⟩ γ' ⟨hγ', h'⟩
    refine ⟨fun i => add_pos (hγ i) (hγ' i), fun τ hτ => ?_⟩
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    exact add_le_add (h τ hτ) (h' τ hτ)

/-- **(i) The cone is the set where `σ` is advised.** -/
theorem mem_favorCone [Fintype κ] {F : Finset S} (Φ : κ → S → ℝ) {σ : S} (hσ : σ ∈ F) {γ : κ → ℝ}
    (hγ : ∀ i, 0 < γ i) (c : ℝ) :
    γ ∈ favorCone F Φ σ ↔ Advised F (fun τ => ∑ i, γ i * Φ i τ + c) σ := by
  rw [advised_add_const]
  exact ⟨fun h => ⟨hσ, h.2⟩, fun h => ⟨hγ, h.2⟩⟩

/-- (helper) A constant at every plan adds to the least hazard. -/
theorem Hstar_add_const {g : E → ℝ} (hg : HasLeast g) (c : ℝ) : Hstar (fun e => g e + c) = Hstar g + c := by
  obtain ⟨e₀, h⟩ := hg
  rw [Hstar_eq h, Hstar_eq (g := fun e => g e + c) (e₀ := e₀) fun e => by simpa using h e]

/-- (helper) A positive factor at every plan multiplies the least hazard. -/
theorem Hstar_smul (g : E → ℝ) {r : ℝ} (hr : 0 < r) : Hstar (fun e => r * g e) = r * Hstar g := by
  exact (Real.mul_iInf_of_nonneg hr.le g).symm

/-- **(ii) A route that adds the same amount at every plan changes nothing for `H*`.** -/
theorem advised_Hstar_add_const {F : Finset S} {h : S → E → ℝ} (hl : ∀ τ ∈ F, HasLeast (h τ)) (c : ℝ) (σ : S) :
    Advised F (fun τ => Hstar (fun e => h τ e + c)) σ ↔ Advised F (fun τ => Hstar (h τ)) σ := by
  unfold Advised
  refine and_congr_right fun hσ => forall₂_congr fun τ hτ => ?_
  show Hstar (fun e => h σ e + c) ≤ Hstar (fun e => h τ e + c) ↔ Hstar (h σ) ≤ Hstar (h τ)
  rw [Hstar_add_const (hl σ hσ), Hstar_add_const (hl τ hτ), add_le_add_iff_right]

/-- **(iii) Scaling every potency together changes nothing for `H*`,** when each part of the hazard carries a potency
(`h` is homogeneous of degree one in them), save a part `c` that is the same at every configuration and plan. -/
theorem advised_Hstar_scale {F : Finset S} {h : S → E → (κ → ℝ) → ℝ} {γ : κ → ℝ} {r : ℝ} (hr : 0 < r)
    (hhom : ∀ τ ∈ F, ∀ e, h τ e (r • γ) = r * h τ e γ) (hl : ∀ τ ∈ F, HasLeast (fun e => h τ e γ)) (c : ℝ) (σ : S) :
    Advised F (fun τ => Hstar (fun e => h τ e (r • γ) + c)) σ ↔
      Advised F (fun τ => Hstar (fun e => h τ e γ + c)) σ := by
  have key : ∀ τ ∈ F, Hstar (fun e => h τ e (r • γ)) = r * Hstar (fun e => h τ e γ) := by
    intro τ hτ
    rw [← Hstar_smul _ hr]
    exact congrArg Hstar (funext fun e => hhom τ hτ e)
  have hl' : ∀ τ ∈ F, HasLeast (fun e => h τ e (r • γ)) := by
    intro τ hτ
    obtain ⟨e₀, he⟩ := hl τ hτ
    refine ⟨e₀, fun e => ?_⟩
    simp only [hhom τ hτ]
    exact mul_le_mul_of_nonneg_left (he e) hr.le
  rw [advised_Hstar_add_const hl' c σ, advised_Hstar_add_const hl c σ]
  unfold Advised
  refine and_congr_right fun hσ => forall₂_congr fun τ hτ => ?_
  show Hstar (fun e => h σ e (r • γ)) ≤ Hstar (fun e => h τ e (r • γ)) ↔
    Hstar (fun e => h σ e γ) ≤ Hstar (fun e => h τ e γ)
  rw [key σ hσ, key τ hτ, mul_le_mul_iff_right₀ hr]

/-- **The least plans do not move either** when a constant is added or the hazard is multiplied by `r > 0`, so what the
second stage of the advice reads from them does not. -/
theorem least_plans_same (g : E → ℝ) (c : ℝ) {r : ℝ} (hr : 0 < r) (e₀ : E) :
    (∀ e, r * g e₀ + c ≤ r * g e + c) ↔ ∀ e, g e₀ ≤ g e := by
  exact forall_congr' fun e => by rw [add_le_add_iff_right, mul_le_mul_iff_right₀ hr]

/-- **(iv) For `H*`, the potencies that favor `σ` over `σ'` are closed under positive factors** (a cone), when each
part of the hazard carries a potency. `advised_not_convex` shows that they need not be convex. -/
theorem favor_is_cone {h : S → E → (κ → ℝ) → ℝ} (hhom : ∀ τ e γ (r : ℝ), 0 < r → h τ e (r • γ) = r * h τ e γ)
    (σ σ' : S) {γ : κ → ℝ} {r : ℝ} (hr : 0 < r)
    (hle : Hstar (fun e => h σ e γ) ≤ Hstar (fun e => h σ' e γ)) :
    Hstar (fun e => h σ e (r • γ)) ≤ Hstar (fun e => h σ' e (r • γ)) := by
  simp only [hhom _ _ _ _ hr]
  rw [Hstar_smul _ hr, Hstar_smul _ hr]
  exact mul_le_mul_of_nonneg_left hle hr.le

/-- The potencies at which `σ` with the plan `e` has the least hazard of all pairs, for a hazard `∑ γ_i Φ_i(σ, e)`. It
is a convex cone. -/
def pairCone [Fintype κ] (F : Finset S) (Φ : κ → S → E → ℝ) (σ : S) (e : E) : ConvexCone ℝ (κ → ℝ) where
  carrier := {γ | (∀ i, 0 < γ i) ∧ ∀ τ ∈ F, ∀ e', ∑ i, γ i * Φ i σ e ≤ ∑ i, γ i * Φ i τ e'}
  smul_mem' := by
    rintro r hr γ ⟨hγ, h⟩
    refine ⟨fun i => mul_pos hr (hγ i), fun τ hτ e' => ?_⟩
    have := mul_le_mul_of_nonneg_left (h τ hτ e') hr.le
    simpa only [Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc] using this
  add_mem' := by
    rintro γ ⟨hγ, h⟩ γ' ⟨hγ', h'⟩
    refine ⟨fun i => add_pos (hγ i) (hγ' i), fun τ hτ e' => ?_⟩
    simp only [Pi.add_apply, add_mul, sum_add_distrib]
    exact add_le_add (h τ hτ e') (h' τ hτ e')

/-- **The corrected cone.** For a hazard `∑ γ_i Φ_i(σ, e) + c`, with `c` the same at every configuration and plan, the
potencies at which `σ` is advised for `H*` are the union of the convex cones `pairCone F Φ σ e`, one for each plan
`e`: in the cone of `e`, the plan `e` is a least plan. -/
theorem advised_iff_mem_pairCone [Fintype κ] {F : Finset S} (Φ : κ → S → E → ℝ) {σ : S} (hσ : σ ∈ F) {γ : κ → ℝ}
    (hγ : ∀ i, 0 < γ i) (hl : ∀ τ ∈ F, HasLeast (fun e => ∑ i, γ i * Φ i τ e)) (c : ℝ) :
    Advised F (fun τ => Hstar (fun e => ∑ i, γ i * Φ i τ e + c)) σ ↔ ∃ e, γ ∈ pairCone F Φ σ e := by
  rw [advised_Hstar_add_const (h := fun τ e => ∑ i, γ i * Φ i τ e) hl c σ, advised_iff_pair hl]
  constructor
  · rintro ⟨-, e, he⟩
    exact ⟨e, hγ, he⟩
  · rintro ⟨e, -, he⟩
    exact ⟨hσ, e, he⟩

/-! ### 3. What wrong inputs cost -/

/-- **The regret bound for the plan computed with the advice.** The true hazard `h` lies between `Kl` and `Ku` times
the hazard `hh` the advice was computed on, at every configuration and plan. Then the configuration and plan least on
`hh` have a true hazard at most `Ku / Kl` times the least true hazard of any configuration over plans. -/
theorem regret_pair {F : Finset S} {h hh : S → E → ℝ} {Kl Ku : ℝ} (hKl : 0 < Kl) (hK : Kl ≤ Ku)
    (hlow : ∀ τ ∈ F, ∀ e, Kl * hh τ e ≤ h τ e) (hup : ∀ τ ∈ F, ∀ e, h τ e ≤ Ku * hh τ e) {σ : S} (hσ : σ ∈ F) {e : E}
    (hadv : ∀ τ ∈ F, ∀ e', hh σ e ≤ hh τ e') {τ : S} (hτ : τ ∈ F) :
    h σ e ≤ Ku / Kl * Hstar (h τ) := by
  have : Nonempty E := ⟨e⟩
  have hKu : 0 < Ku := hKl.trans_le hK
  have key : ∀ e', Kl * h σ e / Ku ≤ h τ e' := by
    intro e'
    have h1 := hup σ hσ e
    have h2 := hadv τ hτ e'
    have h3 := hlow τ hτ e'
    rw [div_le_iff₀ hKu]
    nlinarith [mul_le_mul_of_nonneg_left h1 hKl.le, mul_le_mul_of_nonneg_left h2 (mul_pos hKl hKu).le,
      mul_le_mul_of_nonneg_left h3 hKu.le]
  have h4 : Kl * h σ e / Ku ≤ Hstar (h τ) := le_ciInf key
  rw [div_le_iff₀ hKu] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ hKl]
  linarith

/-- **The regret bound for `H*` (Proposition 10.27(c)).** Under the same premise, the configuration advised on the
least hazards of `hh` has a true `H*` at most `Ku / Kl` times the true `H*` of any feasible configuration, the least
one included. -/
theorem regret_Hstar {F : Finset S} {h hh : S → E → ℝ} {Kl Ku : ℝ} (hKl : 0 < Kl) (hK : Kl ≤ Ku)
    (hlow : ∀ τ ∈ F, ∀ e, Kl * hh τ e ≤ h τ e) (hup : ∀ τ ∈ F, ∀ e, h τ e ≤ Ku * hh τ e)
    (hl : ∀ τ ∈ F, HasLeast (h τ)) (hlh : ∀ τ ∈ F, HasLeast (hh τ)) {σ : S}
    (hadv : Advised F (fun τ => Hstar (hh τ)) σ) {τ : S} (hτ : τ ∈ F) :
    Hstar (h σ) ≤ Ku / Kl * Hstar (h τ) := by
  obtain ⟨hσ, e, he⟩ := (advised_iff_pair hlh σ).1 hadv
  exact ((hl σ hσ).le e).trans (regret_pair hKl hK hlow hup hσ he hτ)

/-- **Potencies entered wrong meet the premise.** Each true potency lies between `Kl` and `Ku` times the one entered,
with `Kl ≤ 1 ≤ Ku`; the part `P` that no potency multiplies is entered exactly, and may depend on the configuration
and the plan. Parts of a hazard are never negative. -/
theorem potency_premise [Fintype κ] {Φ : κ → ℝ} (hΦ : ∀ i, 0 ≤ Φ i) {P : ℝ} (hP : 0 ≤ P) {γ γh : κ → ℝ} {Kl Ku : ℝ}
    (h1 : Kl ≤ 1) (h2 : 1 ≤ Ku) (hlow : ∀ i, Kl * γh i ≤ γ i) (hup : ∀ i, γ i ≤ Ku * γh i) :
    Kl * (∑ i, γh i * Φ i + P) ≤ ∑ i, γ i * Φ i + P ∧ ∑ i, γ i * Φ i + P ≤ Ku * (∑ i, γh i * Φ i + P) := by
  constructor
  · rw [mul_add, mul_sum]
    refine add_le_add (sum_le_sum fun i _ => ?_) (by nlinarith)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlow i) (hΦ i)
  · rw [mul_add, mul_sum]
    refine add_le_add (sum_le_sum fun i _ => ?_) (by nlinarith)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hup i) (hΦ i)

/-- **The regret bound for potencies entered wrong,** for `H*`. -/
theorem regret_potency [Fintype κ] {F : Finset S} {Φ : κ → S → E → ℝ} (hΦ : ∀ i, ∀ τ ∈ F, ∀ e, 0 ≤ Φ i τ e)
    {P : S → E → ℝ} (hP : ∀ τ ∈ F, ∀ e, 0 ≤ P τ e) {γ γh : κ → ℝ} {Kl Ku : ℝ} (hKl : 0 < Kl) (h1 : Kl ≤ 1)
    (h2 : 1 ≤ Ku) (hlow : ∀ i, Kl * γh i ≤ γ i) (hup : ∀ i, γ i ≤ Ku * γh i)
    (hl : ∀ τ ∈ F, HasLeast (fun e => ∑ i, γ i * Φ i τ e + P τ e))
    (hlh : ∀ τ ∈ F, HasLeast (fun e => ∑ i, γh i * Φ i τ e + P τ e)) {σ : S}
    (hadv : Advised F (fun τ => Hstar (fun e => ∑ i, γh i * Φ i τ e + P τ e)) σ) {τ : S} (hτ : τ ∈ F) :
    Hstar (fun e => ∑ i, γ i * Φ i σ e + P σ e) ≤ Ku / Kl * Hstar (fun e => ∑ i, γ i * Φ i τ e + P τ e) := by
  exact regret_Hstar (h := fun τ e => ∑ i, γ i * Φ i τ e + P τ e) (hh := fun τ e => ∑ i, γh i * Φ i τ e + P τ e)
    hKl (h1.trans h2)
    (fun τ hτ e => (potency_premise (fun i => hΦ i τ hτ e) (hP τ hτ e) h1 h2 hlow hup).1)
    (fun τ hτ e => (potency_premise (fun i => hΦ i τ hτ e) (hP τ hτ e) h1 h2 hlow hup).2) hl hlh hadv hτ

/-- **Upper ends.** When each potency is entered at an upper end that overstates it by a factor at most `R`, the
advice costs at most the factor `R`, whatever the part that no potency multiplies. -/
theorem regret_upper_ends [Fintype κ] {F : Finset S} {Φ : κ → S → E → ℝ} (hΦ : ∀ i, ∀ τ ∈ F, ∀ e, 0 ≤ Φ i τ e)
    {P : S → E → ℝ} (hP : ∀ τ ∈ F, ∀ e, 0 ≤ P τ e) {γ γh : κ → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hlow : ∀ i, γ i ≤ γh i) (hup : ∀ i, γh i ≤ R * γ i)
    (hl : ∀ τ ∈ F, HasLeast (fun e => ∑ i, γ i * Φ i τ e + P τ e))
    (hlh : ∀ τ ∈ F, HasLeast (fun e => ∑ i, γh i * Φ i τ e + P τ e)) {σ : S}
    (hadv : Advised F (fun τ => Hstar (fun e => ∑ i, γh i * Φ i τ e + P τ e)) σ) {τ : S} (hτ : τ ∈ F) :
    Hstar (fun e => ∑ i, γ i * Φ i σ e + P σ e) ≤ R * Hstar (fun e => ∑ i, γ i * Φ i τ e + P τ e) := by
  have hR0 : 0 < R := by linarith
  have h := regret_potency hΦ hP (γ := γ) (γh := γh) (Kl := 1 / R) (Ku := 1) (by positivity)
    ((div_le_one hR0).2 hR) le_rfl
    (fun i => by rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hR0]; linarith [hup i])
    (fun i => by linarith [hlow i]) hl hlh hadv hτ
  simpa using h

/-- **When the rest is the same everywhere, only the spread counts.** If the part that no potency multiplies is one
`c ≥ 0` at every configuration and plan, the bound `Ku / Kl` holds without `Kl ≤ 1 ≤ Ku`: a common factor on every
potency costs nothing. -/
theorem regret_potency_const [Fintype κ] {F : Finset S} {Φ : κ → S → E → ℝ} (hΦ : ∀ i, ∀ τ ∈ F, ∀ e, 0 ≤ Φ i τ e)
    {c : ℝ} (hc : 0 ≤ c) {γ γh : κ → ℝ} {Kl Ku : ℝ} (hKl : 0 < Kl) (hK : Kl ≤ Ku)
    (hlow : ∀ i, Kl * γh i ≤ γ i) (hup : ∀ i, γ i ≤ Ku * γh i)
    (hl : ∀ τ ∈ F, HasLeast (fun e => ∑ i, γ i * Φ i τ e))
    (hlh : ∀ τ ∈ F, HasLeast (fun e => ∑ i, γh i * Φ i τ e)) {σ : S}
    (hadv : Advised F (fun τ => Hstar (fun e => ∑ i, γh i * Φ i τ e + c)) σ) {τ : S} (hτ : τ ∈ F) :
    Hstar (fun e => ∑ i, γ i * Φ i σ e + c) ≤ Ku / Kl * Hstar (fun e => ∑ i, γ i * Φ i τ e + c) := by
  rw [advised_Hstar_add_const (h := fun τ e => ∑ i, γh i * Φ i τ e) hlh c σ] at hadv
  have hσ := hadv.1
  have h := regret_Hstar (h := fun τ e => ∑ i, γ i * Φ i τ e) (hh := fun τ e => ∑ i, γh i * Φ i τ e) hKl hK
    (fun τ hτ e => by
      rw [mul_sum]; exact sum_le_sum fun i _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hlow i) (hΦ i τ hτ e))
    (fun τ hτ e => by
      rw [mul_sum]; exact sum_le_sum fun i _ => by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hup i) (hΦ i τ hτ e)) hl hlh hadv hτ
  rw [Hstar_add_const (hl σ hσ), Hstar_add_const (hl τ hτ), mul_add]
  have h1 : 1 ≤ Ku / Kl := (one_le_div hKl).2 hK
  nlinarith

/-- Two configurations, each reaching one of two classes of harm with escape bound `1/2` and outside rate `1`, the
first's chances multiplied by `1 - x`. Potencies `γ`. -/
noncomputable def twoClass (x : ℝ) (γ : Fin 2 → ℝ) (σ : Bool) (e : Share) : ℝ :=
  if σ then γ 0 * ((1 - x) * (1 / 2 * e + 1 * (1 - e))) else γ 1 * (1 / 2 * e + 1 * (1 - e))

/-- (helper) -/
theorem Hstar_twoClass_true (x : ℝ) (γ : Fin 2 → ℝ) (h0 : 0 ≤ γ 0) (hx : x ≤ 1) :
    Hstar (twoClass x γ true) = (1 - x) * γ 0 / 2 := by
  rw [Hstar_affine ((1 - x) * γ 0 / 2) ((1 - x) * γ 0) _ fun e => by simp only [twoClass, ite_true]; ring]
  have : 0 ≤ (1 - x) * γ 0 := mul_nonneg (by linarith) h0
  exact min_eq_left (by linarith)

/-- (helper) -/
theorem Hstar_twoClass_false (x : ℝ) (γ : Fin 2 → ℝ) (h1 : 0 ≤ γ 1) :
    Hstar (twoClass x γ false) = γ 1 / 2 := by
  rw [Hstar_affine (γ 1 / 2) (γ 1) _ fun e => by
    simp only [twoClass, Bool.false_eq_true, ite_false]; ring]
  exact min_eq_left (by linarith)

/-- **The factor is attained,** for every `0 < Kl ≤ Ku`, for `H*` with a choice of plans. Both potencies are entered
at `g > 0`, and are truly `Ku g` and `Kl g`. On what was entered the two configurations tie, so the first may be
advised; its true `H*` is exactly `Ku / Kl` times the second's, which is the least. -/
theorem regret_attained {Kl Ku g : ℝ} (hKl : 0 < Kl) (hK : Kl ≤ Ku) (hg : 0 < g) :
    Advised univ (fun τ => Hstar (twoClass 0 ![g, g] τ)) true ∧
    Advised univ (fun τ => Hstar (twoClass 0 ![Ku * g, Kl * g] τ)) false ∧
    0 < Hstar (twoClass 0 ![Ku * g, Kl * g] false) ∧
    Hstar (twoClass 0 ![Ku * g, Kl * g] true) = Ku / Kl * Hstar (twoClass 0 ![Ku * g, Kl * g] false) := by
  have hKu : 0 < Ku := hKl.trans_le hK
  have hug : 0 < Ku * g := mul_pos hKu hg
  have hlg : 0 < Kl * g := mul_pos hKl hg
  have hlu : Kl * g ≤ Ku * g := mul_le_mul_of_nonneg_right hK hg.le
  have e1 : Hstar (twoClass 0 ![g, g] true) = g / 2 := by
    rw [Hstar_twoClass_true _ _ (by simpa using hg.le) (by norm_num)]; simp
  have e2 : Hstar (twoClass 0 ![g, g] false) = g / 2 := by
    rw [Hstar_twoClass_false _ _ (by simpa using hg.le)]; simp
  have e3 : Hstar (twoClass 0 ![Ku * g, Kl * g] true) = Ku * g / 2 := by
    rw [Hstar_twoClass_true _ _ (by simpa using hug.le) (by norm_num)]; simp
  have e4 : Hstar (twoClass 0 ![Ku * g, Kl * g] false) = Kl * g / 2 := by
    rw [Hstar_twoClass_false _ _ (by simpa using hlg.le)]; simp
  refine ⟨⟨mem_univ _, fun τ _ => ?_⟩, ⟨mem_univ _, fun τ _ => ?_⟩, ?_, ?_⟩
  · cases τ
    · show Hstar (twoClass 0 ![g, g] true) ≤ Hstar (twoClass 0 ![g, g] false)
      rw [e1, e2]
    · exact le_rfl
  · cases τ
    · exact le_rfl
    · show Hstar (twoClass 0 ![Ku * g, Kl * g] false) ≤ Hstar (twoClass 0 ![Ku * g, Kl * g] true)
      rw [e3, e4]; linarith
  · rw [e4]; linarith
  · rw [e3, e4]; field_simp

/-- **It is approached without a tie.** With the first configuration's chances lower by a share `x ∈ (0, 1)`, it is the
only one advised on what was entered, and its true `H*` is `(1 - x) Ku / Kl` times the second's. -/
theorem regret_approached {Kl Ku g x : ℝ} (hKl : 0 < Kl) (hK : Kl ≤ Ku) (hg : 0 < g) (hx0 : 0 < x) (hx1 : x < 1) :
    (∀ σ, Advised univ (fun τ => Hstar (twoClass x ![g, g] τ)) σ ↔ σ = true) ∧
    Hstar (twoClass x ![Ku * g, Kl * g] true) =
      (1 - x) * (Ku / Kl) * Hstar (twoClass x ![Ku * g, Kl * g] false) := by
  have hKu : 0 < Ku := hKl.trans_le hK
  constructor
  · refine advised_bool ?_
    show Hstar (twoClass x ![g, g] true) < Hstar (twoClass x ![g, g] false)
    rw [Hstar_twoClass_true _ _ (by simpa using hg.le) hx1.le, Hstar_twoClass_false _ _ (by simpa using hg.le)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [mul_pos hx0 hg]
  · rw [Hstar_twoClass_true _ _ (by simpa using (mul_pos hKu hg).le) hx1.le,
      Hstar_twoClass_false _ _ (by simpa using (mul_pos hKl hg).le)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp

/-- **One class whose level alone is overstated can cost the whole factor.** One party, one class of potency `1/R`
entered at `1`, for `R ≥ 1`, and an own hazard `1/R` on served work in both configurations. The first configuration
has escape bound `0` and outside rate `1`; the second, `1` and `1/R`. On the potency entered they tie at `1/R`, so the
first may be advised; its true `H*` is `1/R`, and the second's is `1/R²`, the least. The factor `R` of
`regret_upper_ends` is attained, though with one class the spread of the factors on the potencies is `1`. -/
theorem regret_level_attained {R : ℝ} (hR : 1 ≤ R) :
    let H : ℝ → Bool → ℝ := fun γ σ =>
      Hstar (roundHazard γ (if σ then 0 else 1) (if σ then 1 else 1 / R) (1 / R) 0)
    Advised univ (H 1) true ∧ Advised univ (H (1 / R)) false ∧ 0 < H (1 / R) false ∧
      H (1 / R) true = R * H (1 / R) false := by
  intro H
  have hR0 : 0 < R := by linarith
  have hinv : 1 / R ≤ 1 := (div_le_one hR0).2 hR
  have hpos : 0 < 1 / R := by positivity
  have hsq : 1 / R * (1 / R) ≤ 1 / R := mul_le_of_le_one_left hpos.le hinv
  have e1 : H 1 true = 1 / R := by
    simp only [H, Hstar_round, ite_true]
    rw [min_eq_left] <;> linarith
  have e2 : H 1 false = 1 / R := by
    simp only [H, Hstar_round, Bool.false_eq_true, ite_false]
    rw [min_eq_right] <;> linarith
  have e3 : H (1 / R) true = 1 / R := by
    simp only [H, Hstar_round, ite_true]
    rw [min_eq_left] <;> linarith
  have e4 : H (1 / R) false = 1 / R * (1 / R) := by
    simp only [H, Hstar_round, Bool.false_eq_true, ite_false]
    rw [min_eq_right] <;> linarith
  refine ⟨⟨mem_univ _, fun τ _ => ?_⟩, ⟨mem_univ _, fun τ _ => ?_⟩, ?_, ?_⟩
  · cases τ
    · rw [e1, e2]
    · exact le_rfl
  · cases τ
    · exact le_rfl
    · rw [e3, e4]; exact hsq
  · rw [e4]; positivity
  · rw [e3, e4]; field_simp

/-- **`Kl ≤ 1 ≤ Ku` is needed.** One class of potency `1/2` entered at `1`: the true potency is `1/2` times the entered
one, so `Kl = Ku = 1/2` and `Ku / Kl = 1`. With the own hazard `3/40` entered exactly, the first configuration alone is
advised, and its true `H*` is `1/8`, against `1/10`. -/
theorem regret_needs_one :
    ((1 / 2 : ℝ) * 1 = 1 / 2 ∧ (1 / 2 : ℝ) / (1 / 2) = 1) ∧
    (∀ σ, Advised univ (fun τ => Hstar (roundHazard 1 (exIota τ) (exLam τ) (3 / 40) 0)) σ ↔ σ = true) ∧
    Hstar (roundHazard (1 / 2) (exIota true) (exLam true) (3 / 40) 0) = 1 / 8 ∧
    Hstar (roundHazard (1 / 2) (exIota false) (exLam false) (3 / 40) 0) = 1 / 10 := by
  refine ⟨by norm_num, potency_level_changes_advice_chances.2, ?_, ?_⟩ <;>
    simp only [Hstar_round, exIota, exLam] <;> norm_num

end Veil.AdvicePlans
