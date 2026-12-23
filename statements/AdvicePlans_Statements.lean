/-
veil: release 55, what the safeguard advice depends on, for the least hazard over plans (Proposition 10.27). STATEMENTS, 22
December 2026.
Every proof here is `sorry`. The proof file `Veil/AdvicePlans.lean` repeats every statement word for word. Helper lemmas carry docstrings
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
  sorry

/-- With a compact set of plans and a continuous hazard some plan is least. -/
theorem hasLeast_of_compact [TopologicalSpace E] [CompactSpace E] [Nonempty E] {g : E → ℝ} (hg : Continuous g) :
    HasLeast g := by
  sorry

/-- Some feasible configuration is advised. -/
theorem exists_advised {F : Finset S} (hF : F.Nonempty) (Φ : S → ℝ) : ∃ σ, Advised F Φ σ := by
  sorry

/-- (helper) -/
theorem HasLeast.le {g : E → ℝ} (hg : HasLeast g) (e : E) : Hstar g ≤ g e := by
  sorry

/-- (helper) A least plan has the least hazard. -/
theorem Hstar_eq {g : E → ℝ} {e₀ : E} (h : ∀ e, g e₀ ≤ g e) : Hstar g = g e₀ := by
  sorry

/-- **The advice on `H*` is the advice on pairs.** `σ` is advised for the least hazard over plans exactly when, with
some plan `e`, it has the least hazard of all pairs of a feasible configuration and a plan. -/
theorem advised_iff_pair {F : Finset S} {h : S → E → ℝ} (hl : ∀ τ ∈ F, HasLeast (h τ)) (σ : S) :
    Advised F (fun τ => Hstar (h τ)) σ ↔ σ ∈ F ∧ ∃ e, ∀ τ ∈ F, ∀ e', h σ e ≤ h τ e' := by
  sorry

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
  sorry

/-- (helper) The least hazard of one party: serve all or refuse all. -/
theorem Hstar_round (γ ι l u uo : ℝ) : Hstar (roundHazard γ ι l u uo) = min (γ * ι + u) (l * (γ + uo)) := by
  sorry

/-- (helper) With two configurations, one that is strictly better is the only one advised. -/
theorem advised_bool {Φ : Bool → ℝ} {b : Bool} (h : Φ b < Φ (!b)) (σ : Bool) :
    Advised univ Φ σ ↔ σ = b := by
  sorry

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
  sorry

/-- **The level of potency changes the advice (against Proposition 10.27(b), one class).** With the own hazard `3/20`
in both configurations, the second is advised at potency `1` and the first at potency `2`. -/
theorem potency_level_changes_advice :
    (∀ σ, Advised univ (fun τ => Hstar (roundHazard 1 (exIota τ) (exLam τ) (3 / 20) 0)) σ ↔ σ = false) ∧
    (∀ σ, Advised univ (fun τ => Hstar (roundHazard 2 (exIota τ) (exLam τ) (3 / 20) 0)) σ ↔ σ = true) := by
  sorry

/-- **The same with potencies that are chances.** With the own hazard `3/40` in both configurations, the second is
advised at potency `1/2` and the first at potency `1`. -/
theorem potency_level_changes_advice_chances :
    (∀ σ, Advised univ (fun τ => Hstar (roundHazard (1 / 2) (exIota τ) (exLam τ) (3 / 40) 0)) σ ↔ σ = false) ∧
    (∀ σ, Advised univ (fun τ => Hstar (roundHazard 1 (exIota τ) (exLam τ) (3 / 40) 0)) σ ↔ σ = true) := by
  sorry

/-- **In a class counted by its worst route, an added route can make a tie.** Routes at `1/2` and `1/4` differ; with a
route at `1` that no safeguard moves in the same class they do not. -/
theorem added_route_in_class_ties : (1 / 4 : ℝ) < 1 / 2 ∧ max (1 / 4 : ℝ) 1 = max (1 / 2) 1 := by
  sorry

/-- (helper) The least of two plans. -/
theorem Hstar_bool (g : Bool → ℝ) : Hstar g = min (g true) (g false) := by
  sorry

/-- Two classes of harm, two plans. The first configuration has hazard `2 γ₁` at one plan and `2 γ₂` at the other; the
second has `(9/10)(γ₁ + γ₂)` at both. -/
noncomputable def coneHazard (γ : Fin 2 → ℝ) (σ : Bool) (e : Bool) : ℝ :=
  if σ then (if e then 2 * γ 0 else 2 * γ 1) else 9 / 10 * (γ 0 + γ 1)

/-- Every part of this hazard carries a potency: it is homogeneous of degree one in them. -/
theorem coneHazard_smul (r : ℝ) (γ : Fin 2 → ℝ) (σ e : Bool) :
    coneHazard (r • γ) σ e = r * coneHazard γ σ e := by
  sorry

/-- (helper) A set that holds two points and not their midpoint is not convex. -/
theorem not_convex_of_midpoint {V : Set (Fin 2 → ℝ)} {x y : Fin 2 → ℝ} (hx : x ∈ V) (hy : y ∈ V)
    (hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∉ V) : ¬ Convex ℝ V := by
  sorry

/-- **The potencies at which a configuration is advised need not form a convex cone (against Proposition 10.27(b)).**
The first configuration is the one advised at `(1, 1/2)` and at `(1/2, 1)`, and the second at the midpoint
`(3/4, 3/4)`. Every part of the hazard carries a potency (`coneHazard_smul`). -/
theorem advised_not_convex :
    (∀ σ, Advised univ (fun τ => Hstar (coneHazard ![1, 1 / 2] τ)) σ ↔ σ = true) ∧
    (∀ σ, Advised univ (fun τ => Hstar (coneHazard ![1 / 2, 1] τ)) σ ↔ σ = true) ∧
    (∀ σ, Advised univ (fun τ => Hstar (coneHazard ![3 / 4, 3 / 4] τ)) σ ↔ σ = false) ∧
    ¬ Convex ℝ {γ : Fin 2 → ℝ | (∀ i, 0 < γ i) ∧ Advised univ (fun τ => Hstar (coneHazard γ τ)) true} := by
  sorry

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
  sorry

/-- **At a fixed plan, a worst case taken across classes with different potencies breaks convexity too.** The first
value is the larger of `γ₁` and `γ₂`, as when the adversary holds one of two parties that carry one class each; the
second is `(4/5)(γ₁ + γ₂)`. The second is advised at `(1, 1/5)` and `(1/5, 1)`, and not at the midpoint. So the cone
needs a hazard that is a sum `∑ γ_i Φ_i` at each plan. -/
theorem advised_not_convex_worst :
    ¬ Convex ℝ {γ : Fin 2 → ℝ | (∀ i, 0 < γ i) ∧
      Advised univ (fun σ : Bool => if σ then max (γ 0) (γ 1) else 4 / 5 * (γ 0 + γ 1)) false} := by
  sorry

/-! ### 2. What is true -/

/-- **A strictly increasing function of the value changes nothing,** whatever the value is, `H*` included. -/
theorem advised_strictMono (F : Finset S) (Φ : S → ℝ) {f : ℝ → ℝ} (hf : StrictMono f) (σ : S) :
    Advised F (fun τ => f (Φ τ)) σ ↔ Advised F Φ σ := by
  sorry

/-- **(i) An added constant changes nothing** for a value that is one sum, such as the hazard at a fixed plan. -/
theorem advised_add_const (F : Finset S) (Φ : S → ℝ) (c : ℝ) (σ : S) :
    Advised F (fun τ => Φ τ + c) σ ↔ Advised F Φ σ := by
  sorry

/-- **(i) A positive factor changes nothing.** For `H*` too: `Hstar (r h) = r Hstar h` (`Hstar_smul`). -/
theorem advised_mul (F : Finset S) (Φ : S → ℝ) {r : ℝ} (hr : 0 < r) (σ : S) :
    Advised F (fun τ => r * Φ τ) σ ↔ Advised F Φ σ := by
  sorry

/-- **(i) At a fixed plan the advice reads the potencies only through their ratios.** The bound is
`∑ γ_i Φ_i(σ) + c`, with `c` the same for every configuration. With one class, the advice is the same at every level
of its potency. -/
theorem advised_scale_potency [Fintype κ] (F : Finset S) (Φ : κ → S → ℝ) (γ : κ → ℝ) (c : ℝ) {r : ℝ} (hr : 0 < r)
    (σ : S) :
    Advised F (fun τ => ∑ i, (r • γ) i * Φ i τ + c) σ ↔ Advised F (fun τ => ∑ i, γ i * Φ i τ + c) σ := by
  sorry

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
  sorry

/-- (helper) A constant at every plan adds to the least hazard. -/
theorem Hstar_add_const {g : E → ℝ} (hg : HasLeast g) (c : ℝ) : Hstar (fun e => g e + c) = Hstar g + c := by
  sorry

/-- (helper) A positive factor at every plan multiplies the least hazard. -/
theorem Hstar_smul (g : E → ℝ) {r : ℝ} (hr : 0 < r) : Hstar (fun e => r * g e) = r * Hstar g := by
  sorry

/-- **(ii) A route that adds the same amount at every plan changes nothing for `H*`.** -/
theorem advised_Hstar_add_const {F : Finset S} {h : S → E → ℝ} (hl : ∀ τ ∈ F, HasLeast (h τ)) (c : ℝ) (σ : S) :
    Advised F (fun τ => Hstar (fun e => h τ e + c)) σ ↔ Advised F (fun τ => Hstar (h τ)) σ := by
  sorry

/-- **(iii) Scaling every potency together changes nothing for `H*`,** when each part of the hazard carries a potency
(`h` is homogeneous of degree one in them), save a part `c` that is the same at every configuration and plan. -/
theorem advised_Hstar_scale {F : Finset S} {h : S → E → (κ → ℝ) → ℝ} {γ : κ → ℝ} {r : ℝ} (hr : 0 < r)
    (hhom : ∀ τ ∈ F, ∀ e, h τ e (r • γ) = r * h τ e γ) (hl : ∀ τ ∈ F, HasLeast (fun e => h τ e γ)) (c : ℝ) (σ : S) :
    Advised F (fun τ => Hstar (fun e => h τ e (r • γ) + c)) σ ↔
      Advised F (fun τ => Hstar (fun e => h τ e γ + c)) σ := by
  sorry

/-- **The least plans do not move either** when a constant is added or the hazard is multiplied by `r > 0`, so what the
second stage of the advice reads from them does not. -/
theorem least_plans_same (g : E → ℝ) (c : ℝ) {r : ℝ} (hr : 0 < r) (e₀ : E) :
    (∀ e, r * g e₀ + c ≤ r * g e + c) ↔ ∀ e, g e₀ ≤ g e := by
  sorry

/-- **(iv) For `H*`, the potencies that favor `σ` over `σ'` are closed under positive factors** (a cone), when each
part of the hazard carries a potency. `advised_not_convex` shows that they need not be convex. -/
theorem favor_is_cone {h : S → E → (κ → ℝ) → ℝ} (hhom : ∀ τ e γ (r : ℝ), 0 < r → h τ e (r • γ) = r * h τ e γ)
    (σ σ' : S) {γ : κ → ℝ} {r : ℝ} (hr : 0 < r)
    (hle : Hstar (fun e => h σ e γ) ≤ Hstar (fun e => h σ' e γ)) :
    Hstar (fun e => h σ e (r • γ)) ≤ Hstar (fun e => h σ' e (r • γ)) := by
  sorry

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
  sorry

/-! ### 3. What wrong inputs cost -/

/-- **The regret bound for the plan computed with the advice.** The true hazard `h` lies between `Kl` and `Ku` times
the hazard `hh` the advice was computed on, at every configuration and plan. Then the configuration and plan least on
`hh` have a true hazard at most `Ku / Kl` times the least true hazard of any configuration over plans. -/
theorem regret_pair {F : Finset S} {h hh : S → E → ℝ} {Kl Ku : ℝ} (hKl : 0 < Kl) (hK : Kl ≤ Ku)
    (hlow : ∀ τ ∈ F, ∀ e, Kl * hh τ e ≤ h τ e) (hup : ∀ τ ∈ F, ∀ e, h τ e ≤ Ku * hh τ e) {σ : S} (hσ : σ ∈ F) {e : E}
    (hadv : ∀ τ ∈ F, ∀ e', hh σ e ≤ hh τ e') {τ : S} (hτ : τ ∈ F) :
    h σ e ≤ Ku / Kl * Hstar (h τ) := by
  sorry

/-- **The regret bound for `H*` (Proposition 10.27(c)).** Under the same premise, the configuration advised on the
least hazards of `hh` has a true `H*` at most `Ku / Kl` times the true `H*` of any feasible configuration, the least
one included. -/
theorem regret_Hstar {F : Finset S} {h hh : S → E → ℝ} {Kl Ku : ℝ} (hKl : 0 < Kl) (hK : Kl ≤ Ku)
    (hlow : ∀ τ ∈ F, ∀ e, Kl * hh τ e ≤ h τ e) (hup : ∀ τ ∈ F, ∀ e, h τ e ≤ Ku * hh τ e)
    (hl : ∀ τ ∈ F, HasLeast (h τ)) (hlh : ∀ τ ∈ F, HasLeast (hh τ)) {σ : S}
    (hadv : Advised F (fun τ => Hstar (hh τ)) σ) {τ : S} (hτ : τ ∈ F) :
    Hstar (h σ) ≤ Ku / Kl * Hstar (h τ) := by
  sorry

/-- **Potencies entered wrong meet the premise.** Each true potency lies between `Kl` and `Ku` times the one entered,
with `Kl ≤ 1 ≤ Ku`; the part `P` that no potency multiplies is entered exactly, and may depend on the configuration
and the plan. Parts of a hazard are never negative. -/
theorem potency_premise [Fintype κ] {Φ : κ → ℝ} (hΦ : ∀ i, 0 ≤ Φ i) {P : ℝ} (hP : 0 ≤ P) {γ γh : κ → ℝ} {Kl Ku : ℝ}
    (h1 : Kl ≤ 1) (h2 : 1 ≤ Ku) (hlow : ∀ i, Kl * γh i ≤ γ i) (hup : ∀ i, γ i ≤ Ku * γh i) :
    Kl * (∑ i, γh i * Φ i + P) ≤ ∑ i, γ i * Φ i + P ∧ ∑ i, γ i * Φ i + P ≤ Ku * (∑ i, γh i * Φ i + P) := by
  sorry

/-- **The regret bound for potencies entered wrong,** for `H*`. -/
theorem regret_potency [Fintype κ] {F : Finset S} {Φ : κ → S → E → ℝ} (hΦ : ∀ i, ∀ τ ∈ F, ∀ e, 0 ≤ Φ i τ e)
    {P : S → E → ℝ} (hP : ∀ τ ∈ F, ∀ e, 0 ≤ P τ e) {γ γh : κ → ℝ} {Kl Ku : ℝ} (hKl : 0 < Kl) (h1 : Kl ≤ 1)
    (h2 : 1 ≤ Ku) (hlow : ∀ i, Kl * γh i ≤ γ i) (hup : ∀ i, γ i ≤ Ku * γh i)
    (hl : ∀ τ ∈ F, HasLeast (fun e => ∑ i, γ i * Φ i τ e + P τ e))
    (hlh : ∀ τ ∈ F, HasLeast (fun e => ∑ i, γh i * Φ i τ e + P τ e)) {σ : S}
    (hadv : Advised F (fun τ => Hstar (fun e => ∑ i, γh i * Φ i τ e + P τ e)) σ) {τ : S} (hτ : τ ∈ F) :
    Hstar (fun e => ∑ i, γ i * Φ i σ e + P σ e) ≤ Ku / Kl * Hstar (fun e => ∑ i, γ i * Φ i τ e + P τ e) := by
  sorry

/-- **Upper ends.** When each potency is entered at an upper end that overstates it by a factor at most `R`, the
advice costs at most the factor `R`, whatever the part that no potency multiplies. -/
theorem regret_upper_ends [Fintype κ] {F : Finset S} {Φ : κ → S → E → ℝ} (hΦ : ∀ i, ∀ τ ∈ F, ∀ e, 0 ≤ Φ i τ e)
    {P : S → E → ℝ} (hP : ∀ τ ∈ F, ∀ e, 0 ≤ P τ e) {γ γh : κ → ℝ} {R : ℝ} (hR : 1 ≤ R)
    (hlow : ∀ i, γ i ≤ γh i) (hup : ∀ i, γh i ≤ R * γ i)
    (hl : ∀ τ ∈ F, HasLeast (fun e => ∑ i, γ i * Φ i τ e + P τ e))
    (hlh : ∀ τ ∈ F, HasLeast (fun e => ∑ i, γh i * Φ i τ e + P τ e)) {σ : S}
    (hadv : Advised F (fun τ => Hstar (fun e => ∑ i, γh i * Φ i τ e + P τ e)) σ) {τ : S} (hτ : τ ∈ F) :
    Hstar (fun e => ∑ i, γ i * Φ i σ e + P σ e) ≤ R * Hstar (fun e => ∑ i, γ i * Φ i τ e + P τ e) := by
  sorry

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
  sorry

/-- Two configurations, each reaching one of two classes of harm with escape bound `1/2` and outside rate `1`, the
first's chances multiplied by `1 - x`. Potencies `γ`. -/
noncomputable def twoClass (x : ℝ) (γ : Fin 2 → ℝ) (σ : Bool) (e : Share) : ℝ :=
  if σ then γ 0 * ((1 - x) * (1 / 2 * e + 1 * (1 - e))) else γ 1 * (1 / 2 * e + 1 * (1 - e))

/-- (helper) -/
theorem Hstar_twoClass_true (x : ℝ) (γ : Fin 2 → ℝ) (h0 : 0 ≤ γ 0) (hx : x ≤ 1) :
    Hstar (twoClass x γ true) = (1 - x) * γ 0 / 2 := by
  sorry

/-- (helper) -/
theorem Hstar_twoClass_false (x : ℝ) (γ : Fin 2 → ℝ) (h1 : 0 ≤ γ 1) :
    Hstar (twoClass x γ false) = γ 1 / 2 := by
  sorry

/-- **The factor is attained,** for every `0 < Kl ≤ Ku`, for `H*` with a choice of plans. Both potencies are entered
at `g > 0`, and are truly `Ku g` and `Kl g`. On what was entered the two configurations tie, so the first may be
advised; its true `H*` is exactly `Ku / Kl` times the second's, which is the least. -/
theorem regret_attained {Kl Ku g : ℝ} (hKl : 0 < Kl) (hK : Kl ≤ Ku) (hg : 0 < g) :
    Advised univ (fun τ => Hstar (twoClass 0 ![g, g] τ)) true ∧
    Advised univ (fun τ => Hstar (twoClass 0 ![Ku * g, Kl * g] τ)) false ∧
    0 < Hstar (twoClass 0 ![Ku * g, Kl * g] false) ∧
    Hstar (twoClass 0 ![Ku * g, Kl * g] true) = Ku / Kl * Hstar (twoClass 0 ![Ku * g, Kl * g] false) := by
  sorry

/-- **It is approached without a tie.** With the first configuration's chances lower by a share `x ∈ (0, 1)`, it is the
only one advised on what was entered, and its true `H*` is `(1 - x) Ku / Kl` times the second's. -/
theorem regret_approached {Kl Ku g x : ℝ} (hKl : 0 < Kl) (hK : Kl ≤ Ku) (hg : 0 < g) (hx0 : 0 < x) (hx1 : x < 1) :
    (∀ σ, Advised univ (fun τ => Hstar (twoClass x ![g, g] τ)) σ ↔ σ = true) ∧
    Hstar (twoClass x ![Ku * g, Kl * g] true) =
      (1 - x) * (Ku / Kl) * Hstar (twoClass x ![Ku * g, Kl * g] false) := by
  sorry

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
  sorry

/-- **`Kl ≤ 1 ≤ Ku` is needed.** One class of potency `1/2` entered at `1`: the true potency is `1/2` times the entered
one, so `Kl = Ku = 1/2` and `Ku / Kl = 1`. With the own hazard `3/40` entered exactly, the first configuration alone is
advised, and its true `H*` is `1/8`, against `1/10`. -/
theorem regret_needs_one :
    ((1 / 2 : ℝ) * 1 = 1 / 2 ∧ (1 / 2 : ℝ) / (1 / 2) = 1) ∧
    (∀ σ, Advised univ (fun τ => Hstar (roundHazard 1 (exIota τ) (exLam τ) (3 / 40) 0)) σ ↔ σ = true) ∧
    Hstar (roundHazard (1 / 2) (exIota true) (exLam true) (3 / 40) 0) = 1 / 8 ∧
    Hstar (roundHazard (1 / 2) (exIota false) (exLam false) (3 / 40) 0) = 1 / 10 := by
  sorry

end Veil.AdvicePlans
