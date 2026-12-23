/-
veil: release 57, what the paper's proofs of Propositions 10.27, 10.30, 10.31, and 10.33 still held on paper.
STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/AdviceRest.lean` repeats every statement word for word. Helper
lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof
with `sorry`.
-/
import Mathlib
import Veil.Advise
import Veil.AdviseProps

/-!
# Veil.AdviceRest: the advice's stability, certification, steps, redundancy, and grids

The advice (Proposition 10.23, `Veil.Advise`) takes a configuration of safeguards of least certified bound within a
budget and thresholds. `Veil.AdviseProps` and `Veil.AdvicePlans` prove most of what it depends on; this module proves
the steps they left to the paper.

1. *Stability (Proposition 10.30).* A route is a formula of products, `⊕` (either of two chances), and powers for
   seats (`Route`). In a read-once route of chances a term that moves by `Ξ` moves the route by at most `Ξ`
   (`read_once_moves`), or `k Ξ` under `k` seats (`seats_route_moves`). The factor `K_Φ` comes by induction over the
   route (`route_ratio`), passes through every way in which a hazard reads its routes (`RatioSafe`, `bound_ratio`),
   and gives the advice's regret, with factors that differ by term, route, and configuration, for a search stopped
   early too (`regret_factors`, `stability`).
2. *What to certify next (Proposition 10.31).* The procedure of (a) ends within as many rounds as there are levels, at
   the least bound over the menu (`certify_ends`), with the sandwich at every round (`certify_sandwich`). In (c), what
   one more draw gains (`draw_gain`), the bound on the sampled part (`sampled_part_le`), and the split of the hours
   that makes it least (`sampled_least`). In (d), the series against the even split: exactly when it is cheaper
   (`series_cheaper_iff`), and that the crossing lies near `e √n` (`series_cheaper_below`,
   `series_cheaper_eventually`).
3. *What the advice depends on (Proposition 10.27).* (d): the least bound within a budget is a step function that
   falls exactly at the costs of the configurations that no other beats (`steps_at_unbeaten`); (e): one safeguard to a
   term is enough (`one_per_term`). What a wrong level of potency costs (`wrong_level`, `high_entry_cost`,
   `upper_end_least_worst`).
4. *Redundancy, priced (Section 10).* With `j` certificates allowed to fail, `j + 1` safeguards to a term are enough
   (`redundancy_count`), and the bound so read holds while at most `j` fail (`redundant_holds`).
5. *What the hardness costs (Proposition 10.33).* (a) `rounds_share`; (b) `frontier_kept`; (d) `one_level_search`,
   `gridUp_spec`, `grid_route`, `grid_count`, `rounded_budget`, `pareto_list`, and `unit_costs_exact`.

Letters: `Ξ` a move of a value or a bound; `K` a factor; `x̃ = −ln(1 − x)`; `z = ln(1/δ)`; `Ṅ` draws an hour; `n` in (d)
of Proposition 10.31 the number of levels, the text's `|𝓛|`; `c` a cost, `Φ` a bound. What stays out: that a problem is
NP-hard and how many steps a program takes, for Mathlib has no model of computation for them. The controls are in
`Veil.AdviceRestControls`.
-/

open Finset Veil.Advise

namespace Veil.AdviceRest

/-! ## 1. Stability of a route (Proposition 10.30) -/

section Routes
variable {τ : Type*}

/-- (definition) **A route's formula.** Its terms `τ` are chances, a potency or a weight at most `1` included; its nodes
are the product, the chance `⊕` of either of two, and a power, the seats that must all miss. -/
inductive Route (τ : Type*) where
  | term (i : τ) : Route τ
  | mul (f g : Route τ) : Route τ
  | either (f g : Route τ) : Route τ
  | seats (f : Route τ) (k : ℕ) : Route τ

/-- (definition) The value of a route at the terms' values `x`. -/
noncomputable def Route.eval (x : τ → ℝ) : Route τ → ℝ
  | .term i => x i
  | .mul f g => f.eval x * g.eval x
  | .either f g => oplus (f.eval x) (g.eval x)
  | .seats f k => f.eval x ^ k

/-- (definition) The terms of a route, each as often as it appears. -/
def Route.terms : Route τ → List τ
  | .term i => [i]
  | .mul f g => f.terms ++ g.terms
  | .either f g => f.terms ++ g.terms
  | .seats f _ => f.terms

/-- (definition) **Read-once**: each term appears once. -/
def Route.ReadOnce (f : Route τ) : Prop := f.terms.Nodup

/-- (definition) The term `i` stands under no power. -/
def Route.Bare (i : τ) : Route τ → Prop
  | .term _ => True
  | .mul f g => f.Bare i ∧ g.Bare i
  | .either f g => f.Bare i ∧ g.Bare i
  | .seats f _ => i ∉ f.terms

/-- (definition) How many times over a move of the term `i` can count: `1` where it appears bare, `k` under `k` seats.
-/
def Route.reach [DecidableEq τ] (i : τ) : Route τ → ℕ
  | .term j => if j = i then 1 else 0
  | .mul f g => f.reach i + g.reach i
  | .either f g => f.reach i + g.reach i
  | .seats f k => k * f.reach i

/-- (helper) A route of chances is a chance. -/
theorem eval_mem {x : τ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (f : Route τ) : f.eval x ∈ Set.Icc (0 : ℝ) 1 := by
  sorry

/-- (helper) A term that does not appear is not reached. -/
theorem reach_eq_zero [DecidableEq τ] {i : τ} (f : Route τ) (h : i ∉ f.terms) : f.reach i = 0 := by
  sorry

/-- (helper) In a read-once route a term under no power is reached at most once. -/
theorem reach_le_one [DecidableEq τ] {i : τ} (f : Route τ) (h : f.ReadOnce) (hb : f.Bare i) : f.reach i ≤ 1 := by
  sorry

/-- (helper) A power of chances moves by at most `k` times the move of its base. -/
theorem abs_pow_sub_le {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    |a ^ k - b ^ k| ≤ k * |a - b| := by
  sorry

/-- **One term moves a route by at most its reach times its own move (Proposition 10.30(a)).** For any route of chances,
read-once or not: when only the term `i` changes, the route changes by at most `f.reach i` times the change of `i`. -/
theorem one_term_moves [DecidableEq τ] {x y : τ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) {i : τ} (hxy : ∀ j, j ≠ i → x j = y j) (f : Route τ) :
    |f.eval x - f.eval y| ≤ f.reach i * |x i - y i| := by
  sorry

/-- **The moves of a read-once route (Proposition 10.30(a)).** In a read-once route of chances, the certificate of a
term under no power that moves by at most `Ξ`, staying a chance, moves the route by at most `Ξ`. -/
theorem read_once_moves [DecidableEq τ] {x y : τ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) {i : τ} (hxy : ∀ j, j ≠ i → x j = y j) {Ξ : ℝ} (hΞ : |x i - y i| ≤ Ξ)
    (f : Route τ) (hf : f.ReadOnce) (hb : f.Bare i) : |f.eval x - f.eval y| ≤ Ξ := by
  sorry

/-- **Under `k` seats (Proposition 10.30(a)).** Let `h` be a read-once route in which `i` stands under no power, such as
`ρ_A` itself or `q̄ ⊕ (1 − d)`. In the route `γ (s̄ ⊕ h ^ k)`, whose other terms are not `i`, a move of `i` by at most
`Ξ` moves the route by at most `k Ξ`. -/
theorem seats_route_moves [DecidableEq τ] {x y : τ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) {i : τ} (hxy : ∀ j, j ≠ i → x j = y j) {Ξ : ℝ} (hΞ : |x i - y i| ≤ Ξ)
    (γ s h : Route τ) (k : ℕ) (hγ : i ∉ γ.terms) (hs : i ∉ s.terms) (hh : h.ReadOnce) (hb : h.Bare i) :
    |(Route.mul γ (.either s (.seats h k))).eval x - (Route.mul γ (.either s (.seats h k))).eval y| ≤ k * Ξ := by
  sorry

/-- (definition) **The factor `K_Φ` of a route** from the factors `K` of its terms: multiply at a product, take the
larger at a `⊕`, and raise to the `k`-th power under `k` seats (Proposition 10.30(b)). -/
noncomputable def Route.factor (K : τ → ℝ) : Route τ → ℝ
  | .term i => K i
  | .mul f g => f.factor K * g.factor K
  | .either f g => max (f.factor K) (g.factor K)
  | .seats f k => f.factor K ^ k

/-- (helper) A route's factor is at least `1` when its terms' factors are. -/
theorem one_le_factor {K : τ → ℝ} (hK : ∀ i, 1 ≤ K i) (f : Route τ) : 1 ≤ f.factor K := by
  sorry

/-- **The induction that gives `K_Φ` (Proposition 10.30(b)).** Let every value of a term, `x i`, be at most `K i ≥ 1`
times its estimate `xh i`, both chances. Then the route's value is at most `K_Φ` times the route on the estimates. With
the two exchanged it is the lower side. The route need not be read-once. -/
theorem route_ratio {x xh K : τ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hxh : ∀ i, xh i ∈ Set.Icc (0 : ℝ) 1)
    (hK : ∀ i, 1 ≤ K i) (h : ∀ i, x i ≤ K i * xh i) (f : Route τ) : f.eval x ≤ f.factor K * f.eval xh := by
  sorry

/-- **The factor of `γ (s̄ ⊕ ρ_A ^ k)` (Proposition 10.30(b)):** `K_γ max(K_s̄, K_ρ ^ k)`. -/
theorem factor_escape (K : τ → ℝ) (γ s ρ : τ) (k : ℕ) :
    (Route.mul (.term γ) (.either (.term s) (.seats (.term ρ) k))).factor K = K γ * max (K s) (K ρ ^ k) := by
  sorry

end Routes

/-! ### From the routes to the bound of a configuration, and to the advice -/

section Bounds
variable {R : Type*}

/-- (definition) **How a bound reads its routes**: at least `0`, rising with each route, and scaled by any factor that
scales every route. -/
structure RatioSafe (A : (R → ℝ) → ℝ) : Prop where
  /-- at least `0` on routes at least `0` -/
  nonneg : ∀ u, (∀ r, 0 ≤ u r) → 0 ≤ A u
  /-- rising with each route -/
  mono : ∀ u v, (∀ r, 0 ≤ u r) → (∀ r, u r ≤ v r) → A u ≤ A v
  /-- scaled with every route -/
  homog : ∀ u c, (∀ r, 0 ≤ u r) → 0 ≤ c → A (fun r => c * u r) = c * A u

/-- One route is such a bound (Proposition 10.30(b)). -/
theorem ratioSafe_route (r : R) : RatioSafe fun u : R → ℝ => u r := by
  sorry

/-- A sum with weights at least `0` of such bounds is one (Proposition 10.30(b)). -/
theorem ratioSafe_sum {κ : Type*} (s : Finset κ) (w : κ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (A : κ → (R → ℝ) → ℝ)
    (hA : ∀ i ∈ s, RatioSafe (A i)) : RatioSafe fun u => ∑ i ∈ s, w i * A i u := by
  sorry

/-- The worst of finitely many such bounds is one: the worst route of a class, and `Top_m`, the worst sum over at most
`m` parties (Proposition 10.30(b)). -/
theorem ratioSafe_sup {κ : Type*} (s : Finset κ) (hs : s.Nonempty) (A : κ → (R → ℝ) → ℝ)
    (hA : ∀ i ∈ s, RatioSafe (A i)) : RatioSafe fun u => s.sup' hs fun i => A i u := by
  sorry

/-- The least over plans of such bounds is one, over any set of plans, finite or not (Proposition 10.30(b)). -/
theorem ratioSafe_plans {E : Type*} [Nonempty E] (A : E → (R → ℝ) → ℝ) (hA : ∀ e, RatioSafe (A e)) :
    RatioSafe fun u => ⨅ e, A e u := by
  sorry

/-- **`Top_m` of weighted routes (Proposition 10.30(b)).** The most that any `m` or fewer of the parties' sums add up to
is such a bound, for weights at least `0` that a plan may set. -/
theorem ratioSafe_top {P : Type*} [Fintype P] (m : ℕ) (w : P → R → ℝ) [Fintype R] (hw : ∀ p r, 0 ≤ w p r) :
    RatioSafe fun u : R → ℝ => ((univ : Finset P).powerset.filter fun s => s.card ≤ m).sup' ⟨∅, by simp⟩
      fun s => ∑ p ∈ s, ∑ r, w p r * u r := by
  sorry

/-- **A configuration's bound is off by at most the largest factor among its routes (Proposition 10.30(b)).** For a
bound that reads its routes so, if each route's true value is at most `K r ≤ KΦ` times its estimate, the bound is at
most `KΦ` times the bound on the estimates. -/
theorem bound_ratio {A : (R → ℝ) → ℝ} (hA : RatioSafe A) {u uh K : R → ℝ} {KΦ : ℝ} (hu : ∀ r, 0 ≤ u r)
    (huh : ∀ r, 0 ≤ uh r) (hKΦ : 0 ≤ KΦ) (hK : ∀ r, K r ≤ KΦ) (h : ∀ r, u r ≤ K r * uh r) : A u ≤ KΦ * A uh := by
  sorry

variable {ι : Type*}

/-- **Factors that differ by configuration, and a search stopped early (Proposition 10.30(b), (c)).** Each feasible
configuration's true bound `Φ` is within its own factor `K σ ≥ 0` of its estimate `Φh`, on both sides. If the advice
`σh` is within a factor `1 + gap` of the least on the estimates, its true bound is within `(1 + gap) K(σh) K(σ)` of that
of every feasible `σ`, the least one, `σ*`, included. At `gap = 0` it is (b). -/
theorem regret_factors (F : Finset ι) (Φ Φh K : ι → ℝ) (hK : ∀ σ ∈ F, 0 ≤ K σ)
    (hup : ∀ σ ∈ F, Φ σ ≤ K σ * Φh σ) (hdn : ∀ σ ∈ F, Φh σ ≤ K σ * Φ σ) {gap : ℝ} (hgap : 0 ≤ gap)
    {σh : ι} (hσ : σh ∈ F) (hadv : ∀ σ ∈ F, Φh σh ≤ (1 + gap) * Φh σ) :
    ∀ σ ∈ F, Φ σh ≤ (1 + gap) * (K σh * K σ) * Φ σ := by
  sorry

/-- (definition) **The factor `K_Φ(σ)` of a configuration**: the largest among its routes, over every route that some
plan charges (Proposition 10.30(b)). -/
noncomputable def cfgFactor {τ : Type*} [Fintype R] [Nonempty R] (route : R → Route τ) (K : τ → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun r => (route r).factor K

/-- **Proposition 10.30(b) and (c), from the terms to the advice.** Each configuration `σ` has its routes, the
certified values `xh σ` that the advice reads and the true ones `x σ`, all chances, each within its factor `K σ i ≥ 1`
of the other. At a plan `e` its hazard reads the routes by `A σ e` (sums with weights at least `0`, `Top_m`, the worst
route of a class; `ratioSafe_sum`, `ratioSafe_top`, `ratioSafe_sup`). Let the configuration `σh` with the plan `eh` be
within a factor `1 + gap` of the least hazard on the values read, over every feasible configuration and plan. Then its
true hazard, at that plan, is at most `(1 + gap) K_Φ(σh) K_Φ(σ)` times the least true hazard of any feasible `σ` over
plans. -/
theorem stability {τ E : Type*} [Fintype R] [Nonempty R] [Nonempty E] (F : Finset ι) (route : ι → R → Route τ)
    (A : ι → E → (R → ℝ) → ℝ) (hA : ∀ σ ∈ F, ∀ e, RatioSafe (A σ e)) (x xh K : ι → τ → ℝ)
    (hx : ∀ σ ∈ F, ∀ i, x σ i ∈ Set.Icc (0 : ℝ) 1) (hxh : ∀ σ ∈ F, ∀ i, xh σ i ∈ Set.Icc (0 : ℝ) 1)
    (hK : ∀ σ ∈ F, ∀ i, 1 ≤ K σ i) (hup : ∀ σ ∈ F, ∀ i, x σ i ≤ K σ i * xh σ i)
    (hdn : ∀ σ ∈ F, ∀ i, xh σ i ≤ K σ i * x σ i) {gap : ℝ} (hgap : 0 ≤ gap) {σh : ι} (hσ : σh ∈ F) (eh : E)
    (hadv : ∀ σ ∈ F, ∀ e, A σh eh (fun r => (route σh r).eval (xh σh)) ≤
      (1 + gap) * A σ e fun r => (route σ r).eval (xh σ)) :
    ∀ σ ∈ F, A σh eh (fun r => (route σh r).eval (x σh)) ≤
      (1 + gap) * (cfgFactor (route σh) (K σh) * cfgFactor (route σ) (K σ)) *
        ⨅ e, A σ e fun r => (route σ r).eval (x σ) := by
  sorry

end Bounds

/-! ## 2. What to certify next (Proposition 10.31) -/

section Certify
variable {L ι : Type*} [DecidableEq L]

/-- (definition) The values the advice reads when the levels of `M` are measured: their certified values `cert`, and the
planned values `plan` of the rest. -/
def mixed (plan cert : L → ℝ) (M : Finset L) (l : L) : ℝ := if l ∈ M then cert l else plan l

/-- (definition) One round of the procedure of Proposition 10.31(a): the advice `pick M` on the values mixed at `M` is
computed, and the levels it uses are measured. -/
def certifyRound (uses : ι → Finset L) (pick : Finset L → ι) (M : Finset L) : Finset L := M ∪ uses (pick M)

/-- (helper) With planned values no better than certified ones, a mixed bound is at most the bound on the certified
values, with equality where the configuration uses measured levels only. -/
theorem mixed_le {plan cert : L → ℝ} (hle : ∀ l, plan l ≤ cert l) {uses : ι → Finset L} {g : ι → (L → ℝ) → ℝ}
    (hmono : ∀ σ, Monotone (g σ)) (hread : ∀ σ v w, (∀ l ∈ uses σ, v l = w l) → g σ v = g σ w) (M : Finset L) (σ : ι) :
    g σ (mixed plan cert M) ≤ g σ cert ∧ (uses σ ⊆ M → g σ (mixed plan cert M) = g σ cert) := by
  sorry

/-- **The sandwich at every round (Proposition 10.31(a)).** Each configuration `σ` of the menu `F` has a bound `g σ`,
monotone in the levels' values, that reads only the levels it uses. With planned values no better than certified ones,
the least once every level is measured lies between the least on the mixed values, `Φ*_mix`, and the least over the
configurations of measured levels, `Φ*_meas`. So `Φ*_meas − Φ*_mix` bounds what all further certification can gain. -/
theorem certify_sandwich {plan cert : L → ℝ} (hle : ∀ l, plan l ≤ cert l) {uses : ι → Finset L}
    {g : ι → (L → ℝ) → ℝ} (hmono : ∀ σ, Monotone (g σ))
    (hread : ∀ σ v w, (∀ l ∈ uses σ, v l = w l) → g σ v = g σ w) (F : Finset ι) (M : Finset L)
    (hM : (F.filter fun σ => uses σ ⊆ M).Nonempty) :
    let mix := F.inf' (hM.mono (filter_subset _ _)) fun σ => g σ (mixed plan cert M)
    let all := F.inf' (hM.mono (filter_subset _ _)) fun σ => g σ cert
    let meas := (F.filter fun σ => uses σ ⊆ M).inf' hM fun σ => g σ (mixed plan cert M)
    mix ≤ all ∧ all ≤ meas ∧ meas - all ≤ meas - mix := by
  sorry

/-- **The procedure ends, at the least bound (Proposition 10.31(a)).** Start with the levels of `M₀` measured. In each
round run the advice on the mixed values (`pick M` is any configuration of the menu `F` least on them), stop if it
uses measured levels only, and otherwise measure the levels it uses. Then for some number of rounds `n`, at most the
number of levels not yet measured at the start, the procedure has not stopped before round `n`, it stops there, and
the configuration it stops at is least on the certified values over the whole menu. -/
theorem certify_ends [Fintype L] {plan cert : L → ℝ} (hle : ∀ l, plan l ≤ cert l) {uses : ι → Finset L}
    {g : ι → (L → ℝ) → ℝ} (hmono : ∀ σ, Monotone (g σ))
    (hread : ∀ σ v w, (∀ l ∈ uses σ, v l = w l) → g σ v = g σ w) (F : Finset ι) (pick : Finset L → ι)
    (hpick : ∀ M, pick M ∈ F ∧ ∀ σ ∈ F, g (pick M) (mixed plan cert M) ≤ g σ (mixed plan cert M)) (M₀ : Finset L) :
    ∃ n ≤ (univ \ M₀).card, let M := (certifyRound uses pick)^[n] M₀
      (∀ k < n, ¬ uses (pick ((certifyRound uses pick)^[k] M₀)) ⊆ (certifyRound uses pick)^[k] M₀) ∧
        uses (pick M) ⊆ M ∧ pick M ∈ F ∧ ∀ σ ∈ F, g (pick M) cert ≤ g σ cert := by
  sorry

end Certify

section Draws

/-- (helper) The clean-record value in its two forms: `1 − δ ^ (1/N) = 1 − exp(−z/N)` with `z = ln(1/δ)`. -/
theorem clean_eq_exp {δ : ℝ} (hδ : 0 < δ) (N : ℝ) : 1 - δ ^ (1 / N) = 1 - Real.exp (-Real.log (1 / δ) / N) := by
  sorry

/-- **What one more draw gains (Proposition 10.31(c)).** A term certified from `N` clean draws at the share `δ` stands
at `x = 1 − δ ^ (1/N)`. If the bound `Φ` has the derivative `Φ'` in this term at `x`, the bound as a function of the
number of draws, read as a real number, falls at the rate `Φ' (1 − x) x̃² / z` a draw, with `x̃ = −ln(1 − x)` and `z =
ln(1/δ)`: the gain of one more draw to first order. -/
theorem draw_gain {δ N : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN : 0 < N) {Φ : ℝ → ℝ} {Φ' : ℝ}
    (hΦ : HasDerivAt Φ Φ' (1 - δ ^ (1 / N))) :
    let x := 1 - δ ^ (1 / N)
    HasDerivAt (fun n : ℝ => Φ (1 - δ ^ (1 / n)))
      (-(Φ' * (1 - x) * (-Real.log (1 - x)) ^ 2 / Real.log (1 / δ))) N := by
  sorry

/-- **The sampled part of a bound (Proposition 10.31(c)).** A bound linear in its terms has weights `w i ≥ 0`; term `i`
is certified from `Ṅ i y i` clean draws, `Ṅ i` an hour for `y i` hours, at the share `δ i`. Its sampled part is at most
`∑ w i z i / (Ṅ i y i)`, with `z i = ln(1/δ i)`. -/
theorem sampled_part_le {τ : Type*} (T : Finset τ) (w δ Nd y : τ → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i)
    (hδ : ∀ i ∈ T, 0 < δ i) :
    ∑ i ∈ T, w i * (1 - δ i ^ (1 / (Nd i * y i))) ≤ ∑ i ∈ T, w i * Real.log (1 / δ i) / (Nd i * y i) := by
  sorry

/-- **The split of the hours that makes the sampled part least (Proposition 10.31(c)).** With positive weights, `z i`,
and rates, and `Y > 0` hours in all, let `s i = √(w i z i / Ṅ i)`. The hours `Y s i / ∑ s` are positive and add up to
`Y`, the bound of `sampled_part_le` is `(∑ s)² / Y` there, and at least that for any other positive hours that add up
to at most `Y`. Twice the hours halve it. -/
theorem sampled_least {τ : Type*} {T : Finset τ} (hT : T.Nonempty) (w z Nd : τ → ℝ) (hw : ∀ i ∈ T, 0 < w i)
    (hz : ∀ i ∈ T, 0 < z i) (hN : ∀ i ∈ T, 0 < Nd i) {Y : ℝ} (hY : 0 < Y) :
    let s : τ → ℝ := fun i => √(w i * z i / Nd i)
    let best : ℝ → τ → ℝ := fun Y i => Y * s i / ∑ j ∈ T, s j
    let part : (τ → ℝ) → ℝ := fun y => ∑ i ∈ T, w i * z i / (Nd i * y i)
    (∀ i ∈ T, 0 < best Y i) ∧ ∑ i ∈ T, best Y i = Y ∧ part (best Y) = (∑ i ∈ T, s i) ^ 2 / Y ∧
      (∀ y : τ → ℝ, (∀ i ∈ T, 0 < y i) → ∑ i ∈ T, y i ≤ Y → (∑ i ∈ T, s i) ^ 2 / Y ≤ part y) ∧
      part (best (2 * Y)) = part (best Y) / 2 := by
  sorry

/-- (helper) `∑ ln(i (i + 1)) = ln j! + ln (j + 1)!`. -/
theorem sum_log_shares (j : ℕ) : ∑ i ∈ range j, Real.log (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
    Real.log (j.factorial) + Real.log ((j + 1).factorial) := by
  sorry

/-- **The series against the even split (Proposition 10.31(d)).** A certified value `x̃ > 0` at a share `δ'` takes
`ln(1/δ')/x̃` draws, read as a real number. The first `j` levels on the series `δ/(i (i + 1))` cost less in all than `j`
levels on an even split of `δ` over `n` levels exactly when `ln j! + ln (j + 1)! < j ln n`. -/
theorem series_cheaper_iff {δ xt : ℝ} (hδ : 0 < δ) (hxt : 0 < xt) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∑ i ∈ range j, Real.log (1 / (δ / (((i : ℝ) + 1) * ((i : ℝ) + 2)))) / xt < j * (Real.log (1 / (δ / n)) / xt) ↔
      Real.log (j.factorial) + Real.log ((j + 1).factorial) < j * Real.log n := by
  sorry

/-- (helper) `j ln j − j ≤ ln j!`. -/
theorem log_factorial_ge (j : ℕ) : j * Real.log j - j ≤ Real.log (j.factorial) := by
  sorry

/-- (helper) `ln j! ≤ j ln j − j + 1 + ln j` for `j ≥ 1`. -/
theorem log_factorial_le {j : ℕ} (hj : 1 ≤ j) : Real.log (j.factorial) ≤ j * Real.log j - j + 1 + Real.log j := by
  sorry

/-- **Where the series is cheaper, `j` is below `e √n` (Proposition 10.31(d)).** -/
theorem series_cheaper_below {n j : ℕ} (hn : 0 < n)
    (h : Real.log (j.factorial) + Real.log ((j + 1).factorial) < j * Real.log n) :
    (j : ℝ) < Real.exp 1 * √n := by
  sorry

/-- **Up to about `e √n` the series is cheaper (Proposition 10.31(d)).** For every `c < e` there is a size from which
on, for every `n` above it and every `1 ≤ j ≤ c √n`, the series costs less than the even split. With
`series_cheaper_below`, the crossing lies near `e √n` as `n` grows. -/
theorem series_cheaper_eventually {c : ℝ} (hc0 : 0 < c) (hc : c < Real.exp 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ c * √n →
      Real.log (j.factorial) + Real.log ((j + 1).factorial) < j * Real.log n := by
  sorry

end Draws

/-! ## 3. What the advice depends on (Proposition 10.27), and what a wrong level of potency costs -/

section Steps
variable {ι : Type*}

/-- (definition) **`Φ*(B)`**, the least bound of a configuration of `F` (those within the thresholds) that costs at most
`B`; `⊤` where none does. -/
noncomputable def leastBound (F : Finset ι) (c Φ : ι → ℝ) (B : ℝ) : WithTop ℝ :=
  (F.filter fun σ => c σ ≤ B).inf fun σ => ((Φ σ : ℝ) : WithTop ℝ)

/-- (definition) No configuration of `F` beats `σ`: none costs no more, has no larger bound, and less of one of the
two. -/
def Unbeaten (F : Finset ι) (c Φ : ι → ℝ) (σ : ι) : Prop :=
  σ ∈ F ∧ ∀ ρ ∈ F, ¬ (c ρ ≤ c σ ∧ Φ ρ ≤ Φ σ ∧ (c ρ < c σ ∨ Φ ρ < Φ σ))

/-- (helper) `Φ*` does not rise with the budget. -/
theorem leastBound_antitone (F : Finset ι) (c Φ : ι → ℝ) : Antitone (leastBound F c Φ) := by
  sorry

/-- (helper) Below every configuration within a budget lies an unbeaten one within it. -/
theorem exists_unbeaten (F : Finset ι) (c Φ : ι → ℝ) {σ : ι} (hσ : σ ∈ F) :
    ∃ ρ, Unbeaten F c Φ ρ ∧ c ρ ≤ c σ ∧ Φ ρ ≤ Φ σ := by
  sorry

/-- (helper) At the cost of an unbeaten configuration `Φ*` is its bound, and it is larger at every lower budget. -/
theorem leastBound_at_unbeaten (F : Finset ι) (c Φ : ι → ℝ) {σ : ι} (hσ : Unbeaten F c Φ σ) :
    leastBound F c Φ (c σ) = Φ σ ∧ ∀ B < c σ, (Φ σ : WithTop ℝ) < leastBound F c Φ B := by
  sorry

/-- **`Φ*` is a step function that falls exactly at the costs of the unbeaten configurations (Proposition 10.27(d)).**
For one resource and a finite set `F` of configurations within the thresholds: (i) `Φ*` falls at the budget `B`, being
less there than at every smaller budget, exactly when some configuration that no other one beats costs `B`; (ii)
between two budgets with no such cost above the first and up to the second it does not change; (iii) at the cost of an
unbeaten configuration its value is that configuration's bound. Where nothing is within the budget the value is `⊤`.
-/
theorem steps_at_unbeaten (F : Finset ι) (c Φ : ι → ℝ) :
    (∀ B, (∀ B' < B, leastBound F c Φ B < leastBound F c Φ B') ↔ ∃ σ, Unbeaten F c Φ σ ∧ c σ = B) ∧
      (∀ B B', B ≤ B' → (∀ σ, Unbeaten F c Φ σ → ¬ (B < c σ ∧ c σ ≤ B')) →
        leastBound F c Φ B' = leastBound F c Φ B) ∧
      ∀ σ, Unbeaten F c Φ σ → leastBound F c Φ (c σ) = Φ σ := by
  sorry

end Steps

section WrongLevel
variable {X : Type*}

/-- **What a wrong level of potency costs (Section 10, after Proposition 10.27).** One class of routes: the hazard of an
option `x`, a configuration with a plan, is `b x + γ a x`. The option `x` is least at the potency entered, `γh > 0`; `y`
is any option, the least at the true potency `γ ≥ 0` included. The true hazard of `x` is above that of `y` by at most
`(1 − γ/γh) (b x − b y)`, and also by at most `(γ − γh) (a x − a y)`, whether the entry is too high or too low. -/
theorem wrong_level (a b : X → ℝ) {γ γh : ℝ} (hγ : 0 ≤ γ) (hγh : 0 < γh) {x : X}
    (hx : ∀ y, b x + γh * a x ≤ b y + γh * a y) (y : X) :
    b x + γ * a x - (b y + γ * a y) ≤ (1 - γ / γh) * (b x - b y) ∧
      b x + γ * a x - (b y + γ * a y) ≤ (γ - γh) * (a x - a y) := by
  sorry

/-- **However high an entry is, it costs at most the spread of the part that no potency multiplies (Section 10, after
Proposition 10.27).** With `b` at least `0`, and the potency entered at or above the true one, the excess is at most
`b x − b y` for the option `y` least at the truth, or `0`. -/
theorem high_entry_cost (a b : X → ℝ) {γ γh : ℝ} (hγ : 0 ≤ γ) (hγh : 0 < γh) (hle : γ ≤ γh) {x : X}
    (hx : ∀ y, b x + γh * a x ≤ b y + γh * a y) (y : X) :
    b x + γ * a x - (b y + γ * a y) ≤ max 0 (b x - b y) := by
  sorry

/-- **Why the upper end is entered (Section 10, after Proposition 10.27).** With `a` at least `0`, each option's
hazard is at most what it is at the upper end `γu` over the whole range up to `γu`; so the option least there has a
bound that holds over the range, and no option has a smaller worst case. -/
theorem upper_end_least_worst (a b : X → ℝ) (ha : ∀ x, 0 ≤ a x) {γu : ℝ} {x : X}
    (hx : ∀ y, b x + γu * a x ≤ b y + γu * a y) :
    (∀ γ ≤ γu, b x + γ * a x ≤ b x + γu * a x) ∧
      ∀ y, ∀ W, (∀ γ ≤ γu, b y + γ * a y ≤ W) → b x + γu * a x ≤ W := by
  sorry

end WrongLevel

/-! ## 4. One safeguard on a term, and redundancy, priced -/

section Redundancy
variable {S T : Type*} [DecidableEq S] [DecidableEq T]

/-- (definition) **The value of the term `t`** under the safeguards `σ`: the best of its value without new safeguards,
`base t`, and the certificates `val s` of the installed safeguards that move it. Each safeguard `s` moves the one term
`term s`; a safeguard at each of its levels is a member of its own. -/
noncomputable def termValue (term : S → T) (val : S → ℝ) (base : T → ℝ) (σ : Finset S) (t : T) : ℝ :=
  (σ.filter fun s => term s = t).fold min (base t) val

/-- (definition) **`Φ^[j](σ)`**, the greatest bound `σ` has when any `j` or fewer of its certificates are dropped, each
term falling back on the best certificate it has left. At `j = 0` it is the bound itself (`redundant_zero`). -/
noncomputable def redundant (term : S → T) (val : S → ℝ) (base : T → ℝ) (Φ : (T → ℝ) → ℝ) (j : ℕ) (σ : Finset S) : ℝ :=
  (σ.powerset.filter fun D => D.card ≤ j).sup' ⟨∅, by simp⟩ fun D => Φ (termValue term val base (σ \ D))

variable {term : S → T} {val : S → ℝ} {base : T → ℝ}

omit [DecidableEq S] in
/-- (helper) A lower bound on a term's value. -/
theorem le_termValue_iff {σ : Finset S} {t : T} {v : ℝ} :
    v ≤ termValue term val base σ t ↔ v ≤ base t ∧ ∀ s ∈ σ, term s = t → v ≤ val s := by
  sorry

omit [DecidableEq S] in
/-- (helper) More safeguards, no larger value. -/
theorem termValue_anti {σ σ' : Finset S} (h : σ' ⊆ σ) (t : T) :
    termValue term val base σ t ≤ termValue term val base σ' t := by
  sorry

/-- (helper) With no certificate dropped, `Φ^[0]` is the bound. -/
theorem redundant_zero (Φ : (T → ℝ) → ℝ) (σ : Finset S) :
    redundant term val base Φ 0 σ = Φ (termValue term val base σ) := by
  sorry

/-- **`Φ^[j]` holds while no more than `j` certificates fail (Section 10, "Redundancy, priced").** The true value of
each term, `x t`, is at most its value without new safeguards and at most every installed certificate on it that has
not failed; the bound is monotone. If at most `j` certificates have failed, the true bound is at most `Φ^[j](σ)`. -/
theorem redundant_holds {Φ : (T → ℝ) → ℝ} (hΦ : Monotone Φ) {j : ℕ} {σ failed : Finset S} (hf : failed ⊆ σ)
    (hj : failed.card ≤ j) {x : T → ℝ} (hbase : ∀ t, x t ≤ base t) (hcert : ∀ s ∈ σ, s ∉ failed → x (term s) ≤ val s) :
    Φ x ≤ redundant term val base Φ j σ := by
  sorry

/-- (helper) Of more than `j + 1` safeguards on one term, the one with the largest certificate changes no value of any
term, whichever `j` certificates are dropped. -/
theorem erase_same {σ : Finset S} {t : T} {j : ℕ} (hcard : j + 1 < (σ.filter fun s => term s = t).card) {s₀ : S}
    (hs₀ : s₀ ∈ σ.filter fun s => term s = t) (hmax : ∀ s ∈ σ.filter fun s => term s = t, val s ≤ val s₀)
    {D : Finset S} (hD : D.card ≤ j) :
    termValue term val base (σ.erase s₀ \ D) = termValue term val base (σ \ D) := by
  sorry

/-- (definition) What the feasible sets need: a feasible configuration stays so when safeguards are removed and no
term's value changes, whichever `j` certificates are dropped. A budget on costs at least `0` and thresholds on the
values are such (`thrift_of_budget`). -/
def Thrift (term : S → T) (val : S → ℝ) (base : T → ℝ) (j : ℕ) (Feas : Finset S → Prop) : Prop :=
  ∀ σ σ', σ' ⊆ σ → (∀ D : Finset S, D.card ≤ j → termValue term val base (σ' \ D) = termValue term val base (σ \ D)) →
    Feas σ → Feas σ'

/-- **Budgets and thresholds are such feasible sets.** The budgets `B r` on any number of resources, with costs at least
`0`; thresholds `θ q ≤ m q` on the terms' values, of any form; and any rule, closed under removal, on what may be
installed together, such as at most one level of a safeguard. -/
theorem thrift_of_budget {ρ κ : Type*} (term : S → T) (val : S → ℝ) (base : T → ℝ) (j : ℕ) (c : ρ → S → ℝ)
    (hc : ∀ r s, 0 ≤ c r s) (B : ρ → ℝ) (θ : κ → (T → ℝ) → ℝ) (m : κ → ℝ) (Ok : Finset S → Prop)
    (hOk : ∀ σ σ', σ' ⊆ σ → Ok σ → Ok σ') :
    Thrift term val base j fun σ =>
      (∀ r, ∑ s ∈ σ, c r s ≤ B r) ∧ (∀ q, θ q (termValue term val base σ) ≤ m q) ∧ Ok σ := by
  sorry

/-- (helper) Every feasible configuration has a feasible part with at most `j + 1` safeguards on each term, the same
value of every term whichever `j` certificates are dropped, and no larger cost. -/
theorem thin (j : ℕ) {Feas : Finset S → Prop} (hF : Thrift term val base j Feas) {c : S → ℝ} (hc : ∀ s, 0 ≤ c s)
    {σ : Finset S} (hσ : Feas σ) : ∃ σ' ⊆ σ, Feas σ' ∧ (∀ t, (σ'.filter fun s => term s = t).card ≤ j + 1) ∧
      (∀ D : Finset S, D.card ≤ j → termValue term val base (σ' \ D) = termValue term val base (σ \ D)) ∧
      ∑ s ∈ σ', c s ≤ ∑ s ∈ σ, c s := by
  sorry

/-- (helper) The bound with `j` certificates dropped depends on the values of the terms alone. -/
theorem redundant_congr (Φ : (T → ℝ) → ℝ) {j : ℕ} {σ σ' : Finset S}
    (h : ∀ D : Finset S, D.card ≤ j → termValue term val base (σ' \ D) = termValue term val base (σ \ D)) :
    redundant term val base Φ j σ' = redundant term val base Φ j σ := by
  sorry

/-- (definition) A feasible configuration of least value `f` and, among those, of least cost: what the advice's first
stage takes. -/
def LeastOfLeastCost (Feas : Finset S → Prop) (f : Finset S → ℝ) (c : S → ℝ) (σ : Finset S) : Prop :=
  Feas σ ∧ ∀ ρ, Feas ρ → f σ < f ρ ∨ f σ = f ρ ∧ ∑ s ∈ σ, c s ≤ ∑ s ∈ ρ, c s

/-- **Redundancy, priced (Section 10, after "What the advice does not do").** Each safeguard moves one term,
certificates on a term combine by the best of them, no two share a premise, and costs are at least `0`. Whatever the
bound `Φ` of the terms' values, if some configuration is feasible, some feasible configuration of least `Φ^[j]`, and
among those of least cost, has at most `j + 1` safeguards on each term. When every cost is positive every such
configuration has. -/
theorem redundancy_count [Finite S] (Φ : (T → ℝ) → ℝ) (j : ℕ) {Feas : Finset S → Prop}
    (hF : Thrift term val base j Feas) {c : S → ℝ} (hc : ∀ s, 0 ≤ c s) (hne : ∃ σ, Feas σ) :
    (∃ σ, LeastOfLeastCost Feas (redundant term val base Φ j) c σ ∧
        ∀ t, (σ.filter fun s => term s = t).card ≤ j + 1) ∧
      ((∀ s, 0 < c s) → ∀ σ, LeastOfLeastCost Feas (redundant term val base Φ j) c σ →
        ∀ t, (σ.filter fun s => term s = t).card ≤ j + 1) := by
  sorry

/-- **At most one safeguard on each term (Proposition 10.27(e)).** Each safeguard moves one term, certificates on a
term combine by the best of them, and costs are at least `0`; the budget and the thresholds are as in
`thrift_of_budget`. If some configuration is feasible, some feasible configuration of least bound, and among those of
least cost, has at most one safeguard on each term, and every one has when every cost is positive. -/
theorem one_per_term [Finite S] (Φ : (T → ℝ) → ℝ) {Feas : Finset S → Prop} (hF : Thrift term val base 0 Feas)
    {c : S → ℝ} (hc : ∀ s, 0 ≤ c s) (hne : ∃ σ, Feas σ) :
    (∃ σ, LeastOfLeastCost Feas (fun σ => Φ (termValue term val base σ)) c σ ∧
        ∀ t, (σ.filter fun s => term s = t).card ≤ 1) ∧
      ((∀ s, 0 < c s) → ∀ σ, LeastOfLeastCost Feas (fun σ => Φ (termValue term val base σ)) c σ →
        ∀ t, (σ.filter fun s => term s = t).card ≤ 1) := by
  sorry

/-- (definition) The configuration that a choice of one level or none for each term installs. -/
def ofChoice [Fintype S] (term : S → T) (g : T → Option S) : Finset S := univ.filter fun s => g (term s) = some s

/-- **A search over one level or none for each term (Proposition 10.33(d)).** Under the premises of `one_per_term`,
with `S` the set `𝓛` of levels and `T` the set `𝓣` of moved terms, some configuration of least bound and then of least
cost is one of the choices of a level or none for each term, and there are `(|𝓛| + 1) ^ |𝓣|` choices. -/
theorem one_level_search [Fintype S] [Fintype T] (Φ : (T → ℝ) → ℝ) {Feas : Finset S → Prop}
    (hF : Thrift term val base 0 Feas) {c : S → ℝ} (hc : ∀ s, 0 ≤ c s) (hne : ∃ σ, Feas σ) :
    (∃ g : T → Option S, LeastOfLeastCost Feas (fun σ => Φ (termValue term val base σ)) c (ofChoice term g)) ∧
      Fintype.card (T → Option S) = (Fintype.card S + 1) ^ Fintype.card T := by
  sorry

end Redundancy

/-! ## 5. What the hardness costs (Proposition 10.33) -/

section Hardness

/-- **The share of the rounds (Proposition 10.33(a)).** The allowance `L₀` lasts `L₀ / (Φ + U)` rounds at the bound `Φ`,
each round debited its whole bound and `U ≥ 0`, what the charge adds. A configuration whose bound is a factor `1 + gap`
above the least, `Φs`, carries `gap Φs` more in each round; its rounds are at least the share `1 / (1 + gap)` of the
rounds at the least, as real numbers, and in whole rounds at least the whole part of that share. -/
theorem rounds_share {Φs U gap L₀ : ℝ} (hΦ : 0 ≤ Φs) (hU : 0 ≤ U) (hpos : 0 < Φs + U) (hgap : 0 ≤ gap) (hL : 0 ≤ L₀) :
    (1 + gap) * Φs - Φs = gap * Φs ∧
      1 / (1 + gap) * (L₀ / (Φs + U)) ≤ L₀ / ((1 + gap) * Φs + U) ∧
      ⌊1 / (1 + gap) * (L₀ / (Φs + U))⌋₊ ≤ ⌊L₀ / ((1 + gap) * Φs + U)⌋₊ := by
  sorry

/-- **A block whose options did not change keeps its frontier (Proposition 10.33(b)).** The frontier of a block, as the
advice computes it (`Veil.Advise.front`), reads the costs and values of that block's options alone. -/
theorem frontier_kept {β : Type*} {X : β → Type*} [∀ b, Fintype (X b)] {V : β → Type*} [∀ b, Preorder (V b)]
    {M : Type*} [Preorder M] (c c' : ∀ b, X b → M) (v v' : ∀ b, X b → V b) (b : β) (hc : ∀ x, c b x = c' b x)
    (hv : ∀ x, v b x = v' b x) : front c v b = front c' v' b := by
  sorry

/-- (definition) **A certified value rounded up to the grid of ratio `K₀`**: the least of `1, 1/K₀, 1/K₀², …` that is at
least `x`, for `0 < x ≤ 1`. -/
noncomputable def gridUp (K₀ x : ℝ) : ℝ := (K₀⁻¹) ^ ⌊Real.logb K₀ (1 / x)⌋₊

/-- **Rounding up keeps a certificate valid, and moves it by a factor at most `K₀` (Proposition 10.33(d)).** -/
theorem gridUp_spec {K₀ x : ℝ} (hK : 1 < K₀) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ≤ gridUp K₀ x ∧ gridUp K₀ x ≤ K₀ * x ∧ gridUp K₀ x ∈ Set.Icc (0 : ℝ) 1 := by
  sorry

/-- (helper) Exact terms give an exact route. -/
theorem factor_one {τ : Type*} (f : Route τ) : f.factor (fun _ => (1 : ℝ)) = 1 := by
  sorry

/-- **Rounded values keep every route's bound valid, within `K_Φ` with every factor `K₀` (Proposition 10.33(d)).** -/
theorem grid_route {τ : Type*} {K₀ : ℝ} (hK : 1 < K₀) {x : τ → ℝ} (hx0 : ∀ i, 0 < x i) (hx1 : ∀ i, x i ≤ 1)
    (f : Route τ) : f.eval x ≤ f.eval (fun i => gridUp K₀ (x i)) ∧
      f.eval (fun i => gridUp K₀ (x i)) ≤ f.factor (fun _ => K₀) * f.eval x := by
  sorry

/-- **How many values the grid leaves (Proposition 10.33(d)).** A certificate at least its clean-record value at the
same count is at least `1 − exp(−z/N) ≥ z/(N + z)`, with `z = ln(1/δ)`; and the values from `z/(N + z)` to `1`,
rounded up to the grid of ratio `K₀`, are at most `1 + ln((N + z)/z)/ln K₀` in number. -/
theorem grid_count {K₀ z N : ℝ} (hK : 1 < K₀) (hz : 0 < z) (hN : 0 < N) :
    z / (N + z) ≤ 1 - Real.exp (-z / N) ∧
      (gridUp K₀ '' Set.Icc (z / (N + z)) 1).Finite ∧
      ((gridUp K₀ '' Set.Icc (z / (N + z)) 1).ncard : ℝ) ≤ 1 + Real.log ((N + z) / z) / Real.log K₀ := by
  sorry

variable {S : Type*} [Fintype S] {X : S → Type*}

/-- (definition) The cost of a configuration, one level `σ s` of each safeguard `s`. -/
def cfgCost (c : ∀ s, X s → ℝ) (σ : ∀ s, X s) : ℝ := ∑ s, c s (σ s)

/-- (definition) The step `(K₀ − 1) B / |𝓢|` of the grid of costs. -/
noncomputable def step (S : Type*) [Fintype S] (K₀ B : ℝ) : ℝ := (K₀ - 1) * B / Fintype.card S

/-- (definition) The cost with each safeguard's cost rounded down to a multiple of `u`, in whole steps. -/
noncomputable def roundCost (c : ∀ s, X s → ℝ) (u : ℝ) (σ : ∀ s, X s) : ℤ := ∑ s, ⌊c s (σ s) / u⌋

/-- **Costs rounded down (Proposition 10.33(d)).** With `B > 0`, `K₀ > 1`, and the step `u = (K₀ − 1) B / |𝓢|`: the
rounded budget is `|𝓢| / (K₀ − 1)` steps; and a configuration `σr` of least bound among the feasible ones whose
rounded costs are within it, which the dynamic program of Proposition 10.32(e) finds where it applies, has a bound at
most that of every feasible configuration within `B` at the true costs, and a true cost at most `K₀ B`. -/
theorem rounded_budget [Nonempty S] (c : ∀ s, X s → ℝ) (Feas : (∀ s, X s) → Prop) (Φ : (∀ s, X s) → ℝ) {K₀ B : ℝ}
    (hK : 1 < K₀) (hB : 0 < B) {σr : ∀ s, X s} (hin : (roundCost c (step S K₀ B) σr : ℝ) * step S K₀ B ≤ B)
    (hmin : ∀ σ, Feas σ → (roundCost c (step S K₀ B) σ : ℝ) * step S K₀ B ≤ B → Φ σr ≤ Φ σ) :
    B / step S K₀ B = Fintype.card S / (K₀ - 1) ∧ (∀ σ, Feas σ → cfgCost c σ ≤ B → Φ σr ≤ Φ σ) ∧
      cfgCost c σr ≤ K₀ * B := by
  sorry

/-- **An approximate Pareto set (Proposition 10.33(d)).** Let `out B` be what a scheme returns at the budget `B`: at
`0` a configuration of cost `0` whose bound is at most that of every configuration of cost `0`; at `B > 0` one of cost
at most `K₀ B` whose bound is at most that of every configuration within `B` (`rounded_budget`). Let `c₀ > 0` be at
most every positive cost. Then for every configuration `σ`, those of the frontier included, the list of what it
returns at `0` and at the budgets `c₀, c₀ K₀, c₀ K₀², …` holds one with no larger bound and at most `K₀²` times its
cost; the budgets up to `K₀` times the largest cost suffice, at most `2 + log(cmax / c₀) / log K₀` of them beside `0`.
-/
theorem pareto_list {ι : Type*} (c Φ : ι → ℝ) (hc : ∀ σ, 0 ≤ c σ) {K₀ c₀ cmax : ℝ} (hK : 1 < K₀) (hc₀ : 0 < c₀)
    (hlow : ∀ σ, 0 < c σ → c₀ ≤ c σ) (hhigh : ∀ σ, c σ ≤ cmax) (hle : c₀ ≤ cmax) (out : ℝ → ι)
    (h0 : c (out 0) = 0 ∧ ∀ σ, c σ = 0 → Φ (out 0) ≤ Φ σ)
    (hB : ∀ B, 0 < B → c (out B) ≤ K₀ * B ∧ ∀ σ, c σ ≤ B → Φ (out B) ≤ Φ σ) :
    let m := ⌈Real.logb K₀ (cmax / c₀)⌉₊
    let list := insert (out 0) ((fun n : ℕ => out (c₀ * K₀ ^ n)) '' Set.Iic m)
    (∀ σ, ∃ ρ ∈ list, Φ ρ ≤ Φ σ ∧ c ρ ≤ K₀ ^ 2 * c σ) ∧ ((m : ℝ) + 1 < 2 + Real.log (cmax / c₀) / Real.log K₀) := by
  sorry

/-- **With unit costs a fine grid of costs is exact (Proposition 10.33(d)).** For whole costs, `K₀ − 1 < 1/B` and a
cost at most `K₀ B` give a cost at most `B`. So a scheme polynomial in `1/(K₀ − 1)` on every circumstance would decide
the problem of Proposition 10.32(a); that this needs P = NP is not formalized. -/
theorem unit_costs_exact {n B : ℕ} (hB : 0 < B) {K₀ : ℝ} (hK : K₀ - 1 < 1 / B) (h : (n : ℝ) ≤ K₀ * B) : n ≤ B := by
  sorry

end Hardness

end Veil.AdviceRest
