/-
veil: release 57, what the paper's proofs of Propositions 10.27, 10.30, 10.31, and 10.33 still held on paper.
PROOFS, 23 December 2026.
The statements are those of statements/AdviceRest_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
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
  induction f with
  | term i => exact hx i
  | mul f g hf hg => exact ⟨mul_nonneg hf.1 hg.1, (mul_le_of_le_one_left hg.1 hf.2).trans hg.2⟩
  | either f g hf hg =>
    obtain ⟨a0, a1⟩ := hf
    obtain ⟨b0, b1⟩ := hg
    constructor <;> simp only [Route.eval, oplus] <;> nlinarith
  | seats f k hf => exact ⟨pow_nonneg hf.1 k, pow_le_one₀ hf.1 hf.2⟩

/-- (helper) A term that does not appear is not reached. -/
theorem reach_eq_zero [DecidableEq τ] {i : τ} (f : Route τ) (h : i ∉ f.terms) : f.reach i = 0 := by
  induction f with
  | term j =>
    have : j ≠ i := by
      rintro rfl
      exact h (by simp [Route.terms])
    simp [Route.reach, this]
  | mul f g hf hg =>
    simp only [Route.terms, List.mem_append, not_or] at h
    simp [Route.reach, hf h.1, hg h.2]
  | either f g hf hg =>
    simp only [Route.terms, List.mem_append, not_or] at h
    simp [Route.reach, hf h.1, hg h.2]
  | seats f k hf => simp [Route.reach, hf h]

/-- (helper) In a read-once route a term under no power is reached at most once. -/
theorem reach_le_one [DecidableEq τ] {i : τ} (f : Route τ) (h : f.ReadOnce) (hb : f.Bare i) : f.reach i ≤ 1 := by
  induction f with
  | term j => simp only [Route.reach]; split <;> omega
  | mul f g hf hg =>
    obtain ⟨h1, h2, h3⟩ := List.nodup_append.mp h
    by_cases hi : i ∈ f.terms
    · have : i ∉ g.terms := fun hg => h3 i hi i hg rfl
      simpa [Route.reach, reach_eq_zero g this] using hf h1 hb.1
    · simpa [Route.reach, reach_eq_zero f hi] using hg h2 hb.2
  | either f g hf hg =>
    obtain ⟨h1, h2, h3⟩ := List.nodup_append.mp h
    by_cases hi : i ∈ f.terms
    · have : i ∉ g.terms := fun hg => h3 i hi i hg rfl
      simpa [Route.reach, reach_eq_zero g this] using hf h1 hb.1
    · simpa [Route.reach, reach_eq_zero f hi] using hg h2 hb.2
  | seats f k _ => simp [Route.reach, reach_eq_zero f hb]

/-- (helper) A power of chances moves by at most `k` times the move of its base. -/
theorem abs_pow_sub_le {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    |a ^ k - b ^ k| ≤ k * |a - b| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) := by ring
    have h2 : |a * (a ^ k - b ^ k)| ≤ |a ^ k - b ^ k| := by
      rw [abs_mul, abs_of_nonneg ha.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ha.2
    have h3 : |b ^ k * (a - b)| ≤ |a - b| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hb.1 k)]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hb.1 hb.2)
    rw [h1]
    push_cast
    linarith [abs_add_le (a * (a ^ k - b ^ k)) (b ^ k * (a - b))]

/-- **One term moves a route by at most its reach times its own move (Proposition 10.30(a)).** For any route of chances,
read-once or not: when only the term `i` changes, the route changes by at most `f.reach i` times the change of `i`. -/
theorem one_term_moves [DecidableEq τ] {x y : τ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) {i : τ} (hxy : ∀ j, j ≠ i → x j = y j) (f : Route τ) :
    |f.eval x - f.eval y| ≤ f.reach i * |x i - y i| := by
  induction f with
  | term j =>
    by_cases hj : j = i
    · simp [Route.eval, Route.reach, hj]
    · simp [Route.eval, Route.reach, hj, hxy j hj]
  | mul f g hf hg =>
    have a := eval_mem hx f
    have b := eval_mem hy g
    have h1 : f.eval x * g.eval x - f.eval y * g.eval y =
        f.eval x * (g.eval x - g.eval y) + g.eval y * (f.eval x - f.eval y) := by ring
    have h2 : |f.eval x * (g.eval x - g.eval y)| ≤ |g.eval x - g.eval y| := by
      rw [abs_mul, abs_of_nonneg a.1]
      exact mul_le_of_le_one_left (abs_nonneg _) a.2
    have h3 : |g.eval y * (f.eval x - f.eval y)| ≤ |f.eval x - f.eval y| := by
      rw [abs_mul, abs_of_nonneg b.1]
      exact mul_le_of_le_one_left (abs_nonneg _) b.2
    simp only [Route.eval, Route.reach]
    rw [h1]
    push_cast
    linarith [abs_add_le (f.eval x * (g.eval x - g.eval y)) (g.eval y * (f.eval x - f.eval y))]
  | either f g hf hg =>
    have a := eval_mem hx f
    have b := eval_mem hy g
    have h1 : oplus (f.eval x) (g.eval x) - oplus (f.eval y) (g.eval y) =
        (1 - f.eval x) * (g.eval x - g.eval y) + (1 - g.eval y) * (f.eval x - f.eval y) := by
      simp only [oplus]; ring
    have h2 : |(1 - f.eval x) * (g.eval x - g.eval y)| ≤ |g.eval x - g.eval y| := by
      rw [abs_mul, abs_of_nonneg (by linarith [a.2])]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [a.1])
    have h3 : |(1 - g.eval y) * (f.eval x - f.eval y)| ≤ |f.eval x - f.eval y| := by
      rw [abs_mul, abs_of_nonneg (by linarith [b.2])]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [b.1])
    simp only [Route.eval, Route.reach]
    rw [h1]
    push_cast
    linarith [abs_add_le ((1 - f.eval x) * (g.eval x - g.eval y)) ((1 - g.eval y) * (f.eval x - f.eval y))]
  | seats f k hf =>
    have h1 := abs_pow_sub_le (eval_mem hx f) (eval_mem hy f) k
    have h2 := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) k)
    simp only [Route.eval, Route.reach]
    push_cast
    linarith

/-- **The moves of a read-once route (Proposition 10.30(a)).** In a read-once route of chances, the certificate of a
term under no power that moves by at most `Ξ`, staying a chance, moves the route by at most `Ξ`. -/
theorem read_once_moves [DecidableEq τ] {x y : τ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) {i : τ} (hxy : ∀ j, j ≠ i → x j = y j) {Ξ : ℝ} (hΞ : |x i - y i| ≤ Ξ)
    (f : Route τ) (hf : f.ReadOnce) (hb : f.Bare i) : |f.eval x - f.eval y| ≤ Ξ := by
  have h1 := one_term_moves hx hy hxy f
  have h2 : (f.reach i : ℝ) ≤ 1 := by exact_mod_cast reach_le_one f hf hb
  nlinarith [abs_nonneg (x i - y i)]

/-- **Under `k` seats (Proposition 10.30(a)).** Let `h` be a read-once route in which `i` stands under no power, such as
`ρ_A` itself or `q̄ ⊕ (1 − d)`. In the route `γ (s̄ ⊕ h ^ k)`, whose other terms are not `i`, a move of `i` by at most
`Ξ` moves the route by at most `k Ξ`. -/
theorem seats_route_moves [DecidableEq τ] {x y : τ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) {i : τ} (hxy : ∀ j, j ≠ i → x j = y j) {Ξ : ℝ} (hΞ : |x i - y i| ≤ Ξ)
    (γ s h : Route τ) (k : ℕ) (hγ : i ∉ γ.terms) (hs : i ∉ s.terms) (hh : h.ReadOnce) (hb : h.Bare i) :
    |(Route.mul γ (.either s (.seats h k))).eval x - (Route.mul γ (.either s (.seats h k))).eval y| ≤ k * Ξ := by
  have h1 := one_term_moves hx hy hxy (Route.mul γ (.either s (.seats h k)))
  have h2 : (h.reach i : ℝ) ≤ 1 := by exact_mod_cast reach_le_one h hh hb
  have h3 : (Route.mul γ (.either s (.seats h k))).reach i = k * h.reach i := by
    simp [Route.reach, reach_eq_zero γ hγ, reach_eq_zero s hs]
  rw [h3] at h1
  push_cast at h1
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h4 : (k : ℝ) * h.reach i * |x i - y i| ≤ k * Ξ := by
    have : (h.reach i : ℝ) * |x i - y i| ≤ Ξ := by nlinarith [abs_nonneg (x i - y i)]
    nlinarith
  linarith

/-- (definition) **The factor `K_Φ` of a route** from the factors `K` of its terms: multiply at a product, take the
larger at a `⊕`, and raise to the `k`-th power under `k` seats (Proposition 10.30(b)). -/
noncomputable def Route.factor (K : τ → ℝ) : Route τ → ℝ
  | .term i => K i
  | .mul f g => f.factor K * g.factor K
  | .either f g => max (f.factor K) (g.factor K)
  | .seats f k => f.factor K ^ k

/-- (helper) A route's factor is at least `1` when its terms' factors are. -/
theorem one_le_factor {K : τ → ℝ} (hK : ∀ i, 1 ≤ K i) (f : Route τ) : 1 ≤ f.factor K := by
  induction f with
  | term i => exact hK i
  | mul f g hf hg => exact one_le_mul_of_one_le_of_one_le hf hg
  | either f g hf _ => exact le_max_of_le_left hf
  | seats f k hf => exact one_le_pow₀ hf

/-- **The induction that gives `K_Φ` (Proposition 10.30(b)).** Let every value of a term, `x i`, be at most `K i ≥ 1`
times its estimate `xh i`, both chances. Then the route's value is at most `K_Φ` times the route on the estimates. With
the two exchanged it is the lower side. The route need not be read-once. -/
theorem route_ratio {x xh K : τ → ℝ} (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hxh : ∀ i, xh i ∈ Set.Icc (0 : ℝ) 1)
    (hK : ∀ i, 1 ≤ K i) (h : ∀ i, x i ≤ K i * xh i) (f : Route τ) : f.eval x ≤ f.factor K * f.eval xh := by
  induction f with
  | term i => exact h i
  | mul f g hf hg =>
    have a := eval_mem hx f
    have b := eval_mem hx g
    have a' := eval_mem hxh f
    have kf := one_le_factor hK f
    calc f.eval x * g.eval x ≤ (f.factor K * f.eval xh) * (g.factor K * g.eval xh) :=
          mul_le_mul hf hg b.1 (mul_nonneg (by linarith) a'.1)
      _ = f.factor K * g.factor K * (f.eval xh * g.eval xh) := by ring
  | either f g hf hg =>
    have a := eval_mem hx f
    have b := eval_mem hx g
    have a' := eval_mem hxh f
    have b' := eval_mem hxh g
    exact AdviseProps.oplus_ratio_le a.1 a.2 b.1 b.2 a'.1 a'.2 b'.1 b'.2 (le_max_of_le_left (one_le_factor hK f))
      (hf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) a'.1))
      (hg.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) b'.1))
  | seats f k hf =>
    have a := eval_mem hx f
    calc f.eval x ^ k ≤ (f.factor K * f.eval xh) ^ k := pow_le_pow_left₀ a.1 hf k
      _ = f.factor K ^ k * f.eval xh ^ k := mul_pow _ _ _

/-- **The factor of `γ (s̄ ⊕ ρ_A ^ k)` (Proposition 10.30(b)):** `K_γ max(K_s̄, K_ρ ^ k)`. -/
theorem factor_escape (K : τ → ℝ) (γ s ρ : τ) (k : ℕ) :
    (Route.mul (.term γ) (.either (.term s) (.seats (.term ρ) k))).factor K = K γ * max (K s) (K ρ ^ k) := by
  rfl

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
  exact ⟨fun _ h => h r, fun _ _ _ h => h r, fun _ _ _ _ => rfl⟩

/-- A sum with weights at least `0` of such bounds is one (Proposition 10.30(b)). -/
theorem ratioSafe_sum {κ : Type*} (s : Finset κ) (w : κ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (A : κ → (R → ℝ) → ℝ)
    (hA : ∀ i ∈ s, RatioSafe (A i)) : RatioSafe fun u => ∑ i ∈ s, w i * A i u := by
  refine ⟨fun u hu => sum_nonneg fun i hi => mul_nonneg (hw i hi) ((hA i hi).nonneg u hu),
    fun u v hu huv => sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ((hA i hi).mono u v hu huv) (hw i hi), ?_⟩
  intro u c hu hc
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [(hA i hi).homog u c hu hc]
  ring

/-- The worst of finitely many such bounds is one: the worst route of a class, and `Top_m`, the worst sum over at most
`m` parties (Proposition 10.30(b)). -/
theorem ratioSafe_sup {κ : Type*} (s : Finset κ) (hs : s.Nonempty) (A : κ → (R → ℝ) → ℝ)
    (hA : ∀ i ∈ s, RatioSafe (A i)) : RatioSafe fun u => s.sup' hs fun i => A i u := by
  refine ⟨fun u hu => ?_, fun u v hu huv => ?_, fun u c hu hc => ?_⟩
  · obtain ⟨i, hi⟩ := hs
    exact ((hA i hi).nonneg u hu).trans (le_sup' (fun i => A i u) hi)
  · exact sup'_le _ _ fun i hi => ((hA i hi).mono u v hu huv).trans (le_sup' (fun i => A i v) hi)
  · rw [mul₀_sup' hc]
    exact sup'_congr hs rfl fun i hi => (hA i hi).homog u c hu hc

/-- The least over plans of such bounds is one, over any set of plans, finite or not (Proposition 10.30(b)). -/
theorem ratioSafe_plans {E : Type*} [Nonempty E] (A : E → (R → ℝ) → ℝ) (hA : ∀ e, RatioSafe (A e)) :
    RatioSafe fun u => ⨅ e, A e u := by
  refine ⟨fun u hu => Real.iInf_nonneg fun e => (hA e).nonneg u hu, fun u v hu huv => ?_, fun u c hu hc => ?_⟩
  · exact ciInf_mono ⟨0, by rintro _ ⟨e, rfl⟩; exact (hA e).nonneg u hu⟩ fun e => (hA e).mono u v hu huv
  · rw [Real.mul_iInf_of_nonneg hc]
    exact iInf_congr fun e => (hA e).homog u c hu hc

/-- **`Top_m` of weighted routes (Proposition 10.30(b)).** The most that any `m` or fewer of the parties' sums add up to
is such a bound, for weights at least `0` that a plan may set. -/
theorem ratioSafe_top {P : Type*} [Fintype P] (m : ℕ) (w : P → R → ℝ) [Fintype R] (hw : ∀ p r, 0 ≤ w p r) :
    RatioSafe fun u : R → ℝ => ((univ : Finset P).powerset.filter fun s => s.card ≤ m).sup' ⟨∅, by simp⟩
      fun s => ∑ p ∈ s, ∑ r, w p r * u r := by
  refine ratioSafe_sup _ _ (fun s u => ∑ p ∈ s, ∑ r, w p r * u r) fun s _ => ?_
  have := ratioSafe_sum s (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (fun p u => ∑ r, w p r * u r) fun p _ =>
    ratioSafe_sum univ (w p) (fun r _ => hw p r) (fun r u => u r) fun r _ => ratioSafe_route r
  simpa using this

/-- **A configuration's bound is off by at most the largest factor among its routes (Proposition 10.30(b)).** For a
bound that reads its routes so, if each route's true value is at most `K r ≤ KΦ` times its estimate, the bound is at
most `KΦ` times the bound on the estimates. -/
theorem bound_ratio {A : (R → ℝ) → ℝ} (hA : RatioSafe A) {u uh K : R → ℝ} {KΦ : ℝ} (hu : ∀ r, 0 ≤ u r)
    (huh : ∀ r, 0 ≤ uh r) (hKΦ : 0 ≤ KΦ) (hK : ∀ r, K r ≤ KΦ) (h : ∀ r, u r ≤ K r * uh r) : A u ≤ KΦ * A uh := by
  rw [← hA.homog uh KΦ huh hKΦ]
  exact hA.mono _ _ hu fun r => (h r).trans (mul_le_mul_of_nonneg_right (hK r) (huh r))

variable {ι : Type*}

/-- **Factors that differ by configuration, and a search stopped early (Proposition 10.30(b), (c)).** Each feasible
configuration's true bound `Φ` is within its own factor `K σ ≥ 0` of its estimate `Φh`, on both sides. If the advice
`σh` is within a factor `1 + gap` of the least on the estimates, its true bound is within `(1 + gap) K(σh) K(σ)` of that
of every feasible `σ`, the least one, `σ*`, included. At `gap = 0` it is (b). -/
theorem regret_factors (F : Finset ι) (Φ Φh K : ι → ℝ) (hK : ∀ σ ∈ F, 0 ≤ K σ)
    (hup : ∀ σ ∈ F, Φ σ ≤ K σ * Φh σ) (hdn : ∀ σ ∈ F, Φh σ ≤ K σ * Φ σ) {gap : ℝ} (hgap : 0 ≤ gap)
    {σh : ι} (hσ : σh ∈ F) (hadv : ∀ σ ∈ F, Φh σh ≤ (1 + gap) * Φh σ) :
    ∀ σ ∈ F, Φ σh ≤ (1 + gap) * (K σh * K σ) * Φ σ := by
  intro σ hs
  calc Φ σh ≤ K σh * Φh σh := hup σh hσ
    _ ≤ K σh * ((1 + gap) * Φh σ) := mul_le_mul_of_nonneg_left (hadv σ hs) (hK σh hσ)
    _ ≤ K σh * ((1 + gap) * (K σ * Φ σ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdn σ hs) (by linarith)) (hK σh hσ)
    _ = (1 + gap) * (K σh * K σ) * Φ σ := by ring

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
  have hfac : ∀ σ ∈ F, ∀ r, (route σ r).factor (K σ) ≤ cfgFactor (route σ) (K σ) := fun σ _ r =>
    le_sup' (fun r => (route σ r).factor (K σ)) (mem_univ r)
  have hone : ∀ σ ∈ F, 0 ≤ cfgFactor (route σ) (K σ) := fun σ hs => by
    obtain ⟨r⟩ := ‹Nonempty R›
    linarith [one_le_factor (hK σ hs) (route σ r), hfac σ hs r]
  have h1 : ∀ σ ∈ F, ∀ e, A σ e (fun r => (route σ r).eval (x σ)) ≤
      cfgFactor (route σ) (K σ) * A σ e fun r => (route σ r).eval (xh σ) := fun σ hs e =>
    bound_ratio (hA σ hs e) (fun r => (eval_mem (hx σ hs) _).1) (fun r => (eval_mem (hxh σ hs) _).1) (hone σ hs)
      (hfac σ hs) fun r => route_ratio (hx σ hs) (hxh σ hs) (hK σ hs) (hup σ hs) _
  have h2 : ∀ σ ∈ F, ∀ e, A σ e (fun r => (route σ r).eval (xh σ)) ≤
      cfgFactor (route σ) (K σ) * A σ e fun r => (route σ r).eval (x σ) := fun σ hs e =>
    bound_ratio (hA σ hs e) (fun r => (eval_mem (hxh σ hs) _).1) (fun r => (eval_mem (hx σ hs) _).1) (hone σ hs)
      (hfac σ hs) fun r => route_ratio (hxh σ hs) (hx σ hs) (hK σ hs) (hdn σ hs) _
  intro σ hs
  rw [Real.mul_iInf_of_nonneg (mul_nonneg (by linarith) (mul_nonneg (hone σh hσ) (hone σ hs)))]
  refine le_ciInf fun e => ?_
  calc A σh eh (fun r => (route σh r).eval (x σh))
      ≤ cfgFactor (route σh) (K σh) * A σh eh fun r => (route σh r).eval (xh σh) := h1 σh hσ eh
    _ ≤ cfgFactor (route σh) (K σh) * ((1 + gap) * A σ e fun r => (route σ r).eval (xh σ)) :=
        mul_le_mul_of_nonneg_left (hadv σ hs e) (hone σh hσ)
    _ ≤ cfgFactor (route σh) (K σh) *
          ((1 + gap) * (cfgFactor (route σ) (K σ) * A σ e fun r => (route σ r).eval (x σ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 σ hs e) (by linarith)) (hone σh hσ)
    _ = _ := by ring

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
  refine ⟨hmono σ fun l => ?_, fun h => hread σ _ _ fun l hl => by simp [mixed, h hl]⟩
  by_cases hl : l ∈ M <;> simp [mixed, hl, hle l]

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
  intro mix all meas
  have h1 : mix ≤ all := le_inf' _ _ fun σ hσ => (inf'_le _ hσ).trans (mixed_le hle hmono hread M σ).1
  have h2 : all ≤ meas := le_inf' _ _ fun σ hσ => by
    rw [(mixed_le hle hmono hread M σ).2 (mem_filter.mp hσ).2]
    exact inf'_le (fun σ => g σ cert) (mem_filter.mp hσ).1
  exact ⟨h1, h2, by linarith⟩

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
  have key : ∀ m : ℕ, ∀ M : Finset L, (univ \ M).card ≤ m → ∃ n ≤ (univ \ M).card,
      (∀ k < n, ¬ uses (pick ((certifyRound uses pick)^[k] M)) ⊆ (certifyRound uses pick)^[k] M) ∧
        uses (pick ((certifyRound uses pick)^[n] M)) ⊆ (certifyRound uses pick)^[n] M := by
    intro m
    induction m with
    | zero =>
      intro M hM
      have hall : M = univ := by
        have := card_eq_zero.mp (Nat.le_zero.mp hM)
        exact univ_subset_iff.mp (sdiff_eq_empty_iff_subset.mp this)
      exact ⟨0, Nat.zero_le _, by simp, by simp [hall]⟩
    | succ m ih =>
      intro M hM
      by_cases hs : uses (pick M) ⊆ M
      · exact ⟨0, Nat.zero_le _, by simp, by simpa using hs⟩
      · have hlt : (univ \ certifyRound uses pick M).card < (univ \ M).card := by
          obtain ⟨l, hl, hlM⟩ := not_subset.mp hs
          refine card_lt_card ⟨fun a ha => ?_, fun h => ?_⟩
          · simp only [certifyRound, mem_sdiff, mem_univ, true_and, mem_union, not_or] at ha ⊢
            exact ha.1
          · have := h (mem_sdiff.mpr ⟨mem_univ l, hlM⟩)
            simp [certifyRound, hl] at this
        obtain ⟨n, hn, hbefore, hstop⟩ := ih (certifyRound uses pick M) (by omega)
        refine ⟨n + 1, by omega, fun k hk => ?_, by simpa using hstop⟩
        cases k with
        | zero => simpa using hs
        | succ k => simpa using hbefore k (by omega)
  obtain ⟨n, hn, hbefore, hstop⟩ := key _ M₀ le_rfl
  refine ⟨n, hn, hbefore, hstop, (hpick _).1, fun σ hσ => ?_⟩
  rw [← (mixed_le hle hmono hread _ _).2 hstop]
  exact ((hpick _).2 σ hσ).trans (mixed_le hle hmono hread _ σ).1

end Certify

section Draws

/-- (helper) The clean-record value in its two forms: `1 − δ ^ (1/N) = 1 − exp(−z/N)` with `z = ln(1/δ)`. -/
theorem clean_eq_exp {δ : ℝ} (hδ : 0 < δ) (N : ℝ) : 1 - δ ^ (1 / N) = 1 - Real.exp (-Real.log (1 / δ) / N) := by
  rw [Real.rpow_def_of_pos hδ, one_div δ, Real.log_inv, neg_neg]
  congr 2
  ring

/-- **What one more draw gains (Proposition 10.31(c)).** A term certified from `N` clean draws at the share `δ` stands
at `x = 1 − δ ^ (1/N)`. If the bound `Φ` has the derivative `Φ'` in this term at `x`, the bound as a function of the
number of draws, read as a real number, falls at the rate `Φ' (1 − x) x̃² / z` a draw, with `x̃ = −ln(1 − x)` and `z =
ln(1/δ)`: the gain of one more draw to first order. -/
theorem draw_gain {δ N : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (hN : 0 < N) {Φ : ℝ → ℝ} {Φ' : ℝ}
    (hΦ : HasDerivAt Φ Φ' (1 - δ ^ (1 / N))) :
    let x := 1 - δ ^ (1 / N)
    HasDerivAt (fun n : ℝ => Φ (1 - δ ^ (1 / n)))
      (-(Φ' * (1 - x) * (-Real.log (1 - x)) ^ 2 / Real.log (1 / δ))) N := by
  intro x
  have hz : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ hδ0]; linarith)
  have h1 := AdviseProps.clean_bound_deriv (z := Real.log (1 / δ)) hN.ne'
  have h2 : (fun n : ℝ => 1 - δ ^ (1 / n)) = fun n : ℝ => 1 - Real.exp (-Real.log (1 / δ) / n) :=
    funext fun n => clean_eq_exp hδ0 n
  rw [← h2] at h1
  have h3 : HasDerivAt (fun n : ℝ => Φ (1 - δ ^ (1 / n)))
      (Φ' * -(Real.log (1 / δ) / N ^ 2 * Real.exp (-Real.log (1 / δ) / N))) N := hΦ.comp N h1
  have hx : 1 - x = Real.exp (-Real.log (1 / δ) / N) := by
    have := clean_eq_exp hδ0 N
    simp only [x]; linarith
  convert h3 using 1
  rw [hx, Real.log_exp]
  field_simp

/-- **The sampled part of a bound (Proposition 10.31(c)).** A bound linear in its terms has weights `w i ≥ 0`; term `i`
is certified from `Ṅ i y i` clean draws, `Ṅ i` an hour for `y i` hours, at the share `δ i`. Its sampled part is at most
`∑ w i z i / (Ṅ i y i)`, with `z i = ln(1/δ i)`. -/
theorem sampled_part_le {τ : Type*} (T : Finset τ) (w δ Nd y : τ → ℝ) (hw : ∀ i ∈ T, 0 ≤ w i)
    (hδ : ∀ i ∈ T, 0 < δ i) :
    ∑ i ∈ T, w i * (1 - δ i ^ (1 / (Nd i * y i))) ≤ ∑ i ∈ T, w i * Real.log (1 / δ i) / (Nd i * y i) := by
  refine sum_le_sum fun i hi => ?_
  rw [clean_eq_exp (hδ i hi), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
  have := Real.add_one_le_exp (-Real.log (1 / δ i) / (Nd i * y i))
  rw [neg_div] at this ⊢
  linarith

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
  intro s best part
  have hs : ∀ i ∈ T, 0 < s i := fun i hi => Real.sqrt_pos.mpr (div_pos (mul_pos (hw i hi) (hz i hi)) (hN i hi))
  have hS : 0 < ∑ j ∈ T, s j := sum_pos hs hT
  have hsq : ∀ i ∈ T, s i ^ 2 = w i * z i / Nd i := fun i hi =>
    Real.sq_sqrt (div_pos (mul_pos (hw i hi) (hz i hi)) (hN i hi)).le
  have hval : ∀ Y : ℝ, 0 < Y → part (best Y) = (∑ i ∈ T, s i) ^ 2 / Y := by
    intro Y hY
    have : ∀ i ∈ T, w i * z i / (Nd i * best Y i) = s i * ((∑ j ∈ T, s j) / Y) := by
      intro i hi
      have h1 := hs i hi
      have h2 : w i * z i = s i ^ 2 * Nd i := by rw [hsq i hi, div_mul_cancel₀ _ (hN i hi).ne']
      have h3 := hN i hi
      simp only [best]
      rw [h2]
      field_simp
    simp only [part]
    rw [sum_congr rfl this, ← sum_mul]
    ring
  refine ⟨fun i hi => div_pos (mul_pos hY (hs i hi)) hS, ?_, hval Y hY, fun y hy hsum => ?_, ?_⟩
  · simp only [best]
    rw [← sum_div, ← mul_sum, mul_div_assoc, div_self hS.ne', mul_one]
  · have h1 := AdviseProps.sqrt_allocation T s y hy
    have h2 : ∑ i ∈ T, s i ^ 2 / y i = part y :=
      sum_congr rfl fun i hi => by rw [hsq i hi, div_div]
    rw [h2] at h1
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (sum_pos hy hT) hsum).trans h1
  · rw [hval _ (by linarith), hval Y hY]
    ring

/-- (helper) `∑ ln(i (i + 1)) = ln j! + ln (j + 1)!`. -/
theorem sum_log_shares (j : ℕ) : ∑ i ∈ range j, Real.log (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
    Real.log (j.factorial) + Real.log ((j + 1).factorial) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ (j + 1), Nat.factorial_succ j, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    ring_nf

/-- **The series against the even split (Proposition 10.31(d)).** A certified value `x̃ > 0` at a share `δ'` takes
`ln(1/δ')/x̃` draws, read as a real number. The first `j` levels on the series `δ/(i (i + 1))` cost less in all than `j`
levels on an even split of `δ` over `n` levels exactly when `ln j! + ln (j + 1)! < j ln n`. -/
theorem series_cheaper_iff {δ xt : ℝ} (hδ : 0 < δ) (hxt : 0 < xt) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    ∑ i ∈ range j, Real.log (1 / (δ / (((i : ℝ) + 1) * ((i : ℝ) + 2)))) / xt < j * (Real.log (1 / (δ / n)) / xt) ↔
      Real.log (j.factorial) + Real.log ((j + 1).factorial) < j * Real.log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ i ∈ range j, Real.log (1 / (δ / (((i : ℝ) + 1) * ((i : ℝ) + 2)))) / xt =
      (Real.log (1 / δ) + Real.log (((i : ℝ) + 1) * ((i : ℝ) + 2))) / xt := fun i _ => by
    rw [AdviseProps.split_overhead (by positivity) hδ]
  rw [sum_congr rfl h1, ← sum_div, sum_add_distrib, sum_const, card_range, sum_log_shares,
    AdviseProps.split_overhead hn' hδ, ← mul_div_assoc, div_lt_div_iff_of_pos_right hxt, nsmul_eq_mul, mul_add]
  constructor <;> intro h <;> linarith

/-- (helper) `j ln j − j ≤ ln j!`. -/
theorem log_factorial_ge (j : ℕ) : j * Real.log j - j ≤ Real.log (j.factorial) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have hj' : (0 : ℝ) < j := by exact_mod_cast hj
      have h1 : Real.log ((j + 1 : ℕ) : ℝ) - Real.log j ≤ 1 / j := by
        rw [← Real.log_div (by positivity) hj'.ne']
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((j + 1 : ℕ) : ℝ) / j by positivity)
        have h2 : ((j + 1 : ℕ) : ℝ) / j - 1 = 1 / j := by push_cast; field_simp; ring
        linarith
      have h3 : (j : ℝ) * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) ≤ 1 := by
        calc _ ≤ (j : ℝ) * (1 / j) := mul_le_mul_of_nonneg_left h1 hj'.le
          _ = 1 := by field_simp
      push_cast at h3 ⊢
      nlinarith

/-- (helper) `ln j! ≤ j ln j − j + 1 + ln j` for `j ≥ 1`. -/
theorem log_factorial_le {j : ℕ} (hj : 1 ≤ j) : Real.log (j.factorial) ≤ j * Real.log j - j + 1 + Real.log j := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have h1 : 1 / ((j : ℝ) + 1) ≤ Real.log ((j + 1 : ℕ) : ℝ) - Real.log j := by
      rw [← Real.log_div (by positivity) hj'.ne']
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((j + 1 : ℕ) : ℝ) / j by positivity)
      have h2 : 1 - (((j + 1 : ℕ) : ℝ) / j)⁻¹ = 1 / ((j : ℝ) + 1) := by push_cast; field_simp; ring
      linarith
    have h3 : 1 ≤ ((j : ℝ) + 1) * (Real.log ((j + 1 : ℕ) : ℝ) - Real.log j) := by
      calc (1 : ℝ) = ((j : ℝ) + 1) * (1 / ((j : ℝ) + 1)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    push_cast at h3 ⊢
    nlinarith

/-- **Where the series is cheaper, `j` is below `e √n` (Proposition 10.31(d)).** -/
theorem series_cheaper_below {n j : ℕ} (hn : 0 < n)
    (h : Real.log (j.factorial) + Real.log ((j + 1).factorial) < j * Real.log n) :
    (j : ℝ) < Real.exp 1 * √n := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp at h
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := log_factorial_ge j
  have h2 : Real.log (j.factorial) ≤ Real.log ((j + 1).factorial) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ j))
  have h3 : (j : ℝ) * (2 * Real.log j - 2) < j * Real.log n := by nlinarith
  have h4 : Real.log j < 1 + Real.log n / 2 := by linarith [lt_of_mul_lt_mul_left h3 hj'.le]
  have h5 : Real.log (Real.exp 1 * √n) = 1 + Real.log n / 2 := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (Real.sqrt_pos.mpr hn').ne', Real.log_exp, Real.log_sqrt hn'.le]
  exact (Real.log_lt_log_iff hj' (mul_pos (Real.exp_pos 1) (Real.sqrt_pos.mpr hn'))).mp (h5 ▸ h4)

/-- **Up to about `e √n` the series is cheaper (Proposition 10.31(d)).** For every `c < e` there is a size from which
on, for every `n` above it and every `1 ≤ j ≤ c √n`, the series costs less than the even split. With
`series_cheaper_below`, the crossing lies near `e √n` as `n` grows. -/
theorem series_cheaper_eventually {c : ℝ} (hc0 : 0 < c) (hc : c < Real.exp 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ c * √n →
      Real.log (j.factorial) + Real.log ((j + 1).factorial) < j * Real.log n := by
  have hlc : Real.log c < 1 := by
    have := Real.log_lt_log hc0 hc
    rwa [Real.log_exp] at this
  set a := 2 * (1 - Real.log c) with ha
  have ha0 : 0 < a := by linarith
  -- beyond `J` the linear gain beats the logarithm
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ j : ℕ, J ≤ j → 2 + 3 * Real.log ((j : ℝ) + 1) < a * j := by
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x / x < a / 12 :=
      h1.eventually (gt_mem_nhds (by positivity))
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp h2
    refine ⟨max (max ⌈X⌉₊ 1) ⌈(8 / a : ℝ)⌉₊, fun j hj => ?_⟩
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hj)
    have hjX : X ≤ (j : ℝ) + 1 := by
      have : (⌈X⌉₊ : ℝ) ≤ j := by exact_mod_cast (le_max_left _ _).trans ((le_max_left _ _).trans hj)
      linarith [Nat.le_ceil X]
    have hja : 8 / a ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hj)
    have h3 := hX _ hjX
    rw [div_lt_iff₀ (by linarith)] at h3
    rw [div_le_iff₀ ha0] at hja
    nlinarith
  refine ⟨(J + 1) ^ 2 + 1, fun n hn j hj hjn => ?_⟩
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases hjJ : J ≤ j
  · have h1 := log_factorial_le hj
    have h2 : Real.log ((j + 1).factorial) = Real.log ((j : ℝ) + 1) + Real.log (j.factorial) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      push_cast; rfl
    have h3 : Real.log j ≤ Real.log c + Real.log n / 2 := by
      have := Real.log_le_log hj' hjn
      rwa [Real.log_mul hc0.ne' (Real.sqrt_pos.mpr hn').ne', Real.log_sqrt hn'.le] at this
    have h4 : Real.log j ≤ Real.log ((j : ℝ) + 1) := Real.log_le_log hj' (by linarith)
    have h5 := hJ j hjJ
    have h6 := mul_le_mul_of_nonneg_left h3 hj'.le
    rw [h2]
    nlinarith
  · push Not at hjJ
    have h1 : (j.factorial : ℝ) ≤ ((J : ℝ) + 1) ^ j := by
      have : j.factorial ≤ j ^ j := Nat.factorial_le_pow j
      calc (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast this
        _ ≤ _ := pow_le_pow_left₀ hj'.le (by have : (j : ℝ) ≤ J := by exact_mod_cast hjJ.le
                                             linarith) j
    have h2 : ((j + 1).factorial : ℝ) ≤ ((J : ℝ) + 1) ^ j := by
      have h : ∀ i : ℕ, (i + 1).factorial ≤ (i + 1) ^ i := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          calc (i + 2).factorial = (i + 2) * (i + 1).factorial := Nat.factorial_succ _
            _ ≤ (i + 2) * (i + 1) ^ i := Nat.mul_le_mul_left _ ih
            _ ≤ (i + 2) * (i + 2) ^ i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) i)
            _ = (i + 1 + 1) ^ (i + 1) := by ring
      calc ((j + 1).factorial : ℝ) ≤ ((j : ℝ) + 1) ^ j := by exact_mod_cast h j
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by have : (j : ℝ) ≤ J := by exact_mod_cast hjJ.le
                                                      linarith) j
    have h3 : Real.log (j.factorial) ≤ j * Real.log ((J : ℝ) + 1) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
    have h4 : Real.log ((j + 1).factorial) ≤ j * Real.log ((J : ℝ) + 1) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h2
    have h5 : 2 * Real.log ((J : ℝ) + 1) < Real.log n := by
      have : Real.log (((J : ℝ) + 1) ^ 2) < Real.log n :=
        Real.log_lt_log (by positivity) (by exact_mod_cast (by omega : (J + 1) ^ 2 < n))
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    nlinarith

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
  exact fun _ _ h =>
  inf_mono fun _ hσ => mem_filter.mpr ⟨(mem_filter.mp hσ).1, (mem_filter.mp hσ).2.trans h⟩

/-- (helper) Below every configuration within a budget lies an unbeaten one within it. -/
theorem exists_unbeaten (F : Finset ι) (c Φ : ι → ℝ) {σ : ι} (hσ : σ ∈ F) :
    ∃ ρ, Unbeaten F c Φ ρ ∧ c ρ ≤ c σ ∧ Φ ρ ≤ Φ σ := by
  obtain ⟨ρ, hρ, hmin⟩ := (F.filter fun ρ => c ρ ≤ c σ ∧ Φ ρ ≤ Φ σ).exists_min_image (fun ρ => c ρ + Φ ρ)
    ⟨σ, mem_filter.mpr ⟨hσ, le_rfl, le_rfl⟩⟩
  obtain ⟨hρF, hc, hΦ⟩ := mem_filter.mp hρ
  refine ⟨ρ, ⟨hρF, fun π hπ h => ?_⟩, hc, hΦ⟩
  have := hmin π (mem_filter.mpr ⟨hπ, h.1.trans hc, h.2.1.trans hΦ⟩)
  rcases h with ⟨h1, h2, h3 | h3⟩ <;> linarith

/-- (helper) At the cost of an unbeaten configuration `Φ*` is its bound, and it is larger at every lower budget. -/
theorem leastBound_at_unbeaten (F : Finset ι) (c Φ : ι → ℝ) {σ : ι} (hσ : Unbeaten F c Φ σ) :
    leastBound F c Φ (c σ) = Φ σ ∧ ∀ B < c σ, (Φ σ : WithTop ℝ) < leastBound F c Φ B := by
  refine ⟨le_antisymm (inf_le (mem_filter.mpr ⟨hσ.1, le_rfl⟩)) (Finset.le_inf fun ρ hρ => ?_), fun B hB => ?_⟩
  · obtain ⟨hρF, hc⟩ := mem_filter.mp hρ
    exact WithTop.coe_le_coe.mpr (not_lt.mp fun h => hσ.2 ρ hρF ⟨hc, h.le, Or.inr h⟩)
  · refine (Finset.lt_inf_iff (WithTop.coe_lt_top _)).mpr fun ρ hρ => ?_
    obtain ⟨hρF, hc⟩ := mem_filter.mp hρ
    exact WithTop.coe_lt_coe.mpr (not_le.mp fun h => hσ.2 ρ hρF ⟨(hc.trans_lt hB).le, h, Or.inl (hc.trans_lt hB)⟩)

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
  have hflat : ∀ B B', B ≤ B' → (∀ σ, Unbeaten F c Φ σ → ¬ (B < c σ ∧ c σ ≤ B')) →
      leastBound F c Φ B' = leastBound F c Φ B := by
    intro B B' hBB hno
    refine le_antisymm (leastBound_antitone F c Φ hBB) (Finset.le_inf fun σ hσ => ?_)
    obtain ⟨hσF, hc⟩ := mem_filter.mp hσ
    obtain ⟨ρ, hρ, hρc, hρΦ⟩ := exists_unbeaten F c Φ hσF
    have hρB : c ρ ≤ B := not_lt.mp fun h => hno ρ hρ ⟨h, hρc.trans hc⟩
    exact (inf_le (mem_filter.mpr ⟨hρ.1, hρB⟩)).trans (WithTop.coe_le_coe.mpr hρΦ)
  refine ⟨fun B => ⟨fun h => ?_, ?_⟩, hflat, fun σ hσ => (leastBound_at_unbeaten F c Φ hσ).1⟩
  · by_contra hno
    push Not at hno
    -- a budget below `B` with no unbeaten cost between
    obtain ⟨B', hB', hgap⟩ : ∃ B' < B, ∀ σ ∈ F, c σ < B → c σ ≤ B' := by
      by_cases hne : (F.filter fun σ => c σ < B).Nonempty
      · refine ⟨(F.filter fun σ => c σ < B).sup' hne c, ?_, fun σ hσ hc => le_sup' c (mem_filter.mpr ⟨hσ, hc⟩)⟩
        exact (sup'_lt_iff hne).mpr fun σ hσ => (mem_filter.mp hσ).2
      · refine ⟨B - 1, by linarith, fun σ hσ hc => absurd ⟨σ, mem_filter.mpr ⟨hσ, hc⟩⟩ hne⟩
    refine (h B' hB').ne (hflat B' B hB'.le fun σ hσ hc => ?_)
    rcases hc.2.lt_or_eq with h1 | h1
    · exact absurd (hgap σ hσ.1 h1) (not_le.mpr hc.1)
    · exact hno σ hσ h1
  · rintro ⟨σ, hσ, rfl⟩ B' hB'
    rw [(leastBound_at_unbeaten F c Φ hσ).1]
    exact (leastBound_at_unbeaten F c Φ hσ).2 B' hB'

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
  have h := hx y
  refine ⟨?_, by nlinarith⟩
  have h1 : γ * (a x - a y) ≤ -(γ / γh * (b x - b y)) := by
    have h2 : a x - a y ≤ -((b x - b y) / γh) := by
      rw [← neg_div, le_div_iff₀ hγh]; linarith
    calc γ * (a x - a y) ≤ γ * -((b x - b y) / γh) := mul_le_mul_of_nonneg_left h2 hγ
      _ = -(γ / γh * (b x - b y)) := by ring
  linarith

/-- **However high an entry is, it costs at most the spread of the part that no potency multiplies (Section 10, after
Proposition 10.27).** With `b` at least `0`, and the potency entered at or above the true one, the excess is at most
`b x − b y` for the option `y` least at the truth, or `0`. -/
theorem high_entry_cost (a b : X → ℝ) {γ γh : ℝ} (hγ : 0 ≤ γ) (hγh : 0 < γh) (hle : γ ≤ γh) {x : X}
    (hx : ∀ y, b x + γh * a x ≤ b y + γh * a y) (y : X) :
    b x + γ * a x - (b y + γ * a y) ≤ max 0 (b x - b y) := by
  have h1 := (wrong_level a b hγ hγh hx y).1
  have h2 : 0 ≤ 1 - γ / γh := by rw [sub_nonneg, div_le_one hγh]; exact hle
  have h3 : 1 - γ / γh ≤ 1 := by linarith [div_nonneg hγ hγh.le]
  rcases le_total 0 (b x - b y) with h | h
  · exact h1.trans ((mul_le_of_le_one_left h h3).trans (le_max_right _ _))
  · exact h1.trans ((mul_nonpos_of_nonneg_of_nonpos h2 h).trans (le_max_left _ _))

/-- **Why the upper end is entered (Section 10, after Proposition 10.27).** With `a` at least `0`, each option's
hazard is at most what it is at the upper end `γu` over the whole range up to `γu`; so the option least there has a
bound that holds over the range, and no option has a smaller worst case. -/
theorem upper_end_least_worst (a b : X → ℝ) (ha : ∀ x, 0 ≤ a x) {γu : ℝ} {x : X}
    (hx : ∀ y, b x + γu * a x ≤ b y + γu * a y) :
    (∀ γ ≤ γu, b x + γ * a x ≤ b x + γu * a x) ∧
      ∀ y, ∀ W, (∀ γ ≤ γu, b y + γ * a y ≤ W) → b x + γu * a x ≤ W := by
  exact ⟨fun γ h => by linarith [mul_le_mul_of_nonneg_right h (ha x)], fun y W h => (hx y).trans (h γu le_rfl)⟩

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
  unfold termValue
  rw [Finset.le_fold_min]
  simp only [mem_filter, and_imp]

omit [DecidableEq S] in
/-- (helper) More safeguards, no larger value. -/
theorem termValue_anti {σ σ' : Finset S} (h : σ' ⊆ σ) (t : T) :
    termValue term val base σ t ≤ termValue term val base σ' t := by
  exact le_termValue_iff.mpr ⟨(le_termValue_iff.mp le_rfl).1, fun s hs => (le_termValue_iff.mp le_rfl).2 s (h hs)⟩

/-- (helper) With no certificate dropped, `Φ^[0]` is the bound. -/
theorem redundant_zero (Φ : (T → ℝ) → ℝ) (σ : Finset S) :
    redundant term val base Φ 0 σ = Φ (termValue term val base σ) := by
  unfold redundant
  refine le_antisymm (sup'_le _ _ fun D hD => ?_) ?_
  · have : D = ∅ := card_eq_zero.mp (Nat.le_zero.mp (mem_filter.mp hD).2)
    simp [this]
  · have := le_sup' (s := σ.powerset.filter fun D => D.card ≤ 0)
      (fun D => Φ (termValue term val base (σ \ D))) (b := ∅) (by simp)
    simpa only [sdiff_empty] using this

/-- **`Φ^[j]` holds while no more than `j` certificates fail (Section 10, "Redundancy, priced").** The true value of
each term, `x t`, is at most its value without new safeguards and at most every installed certificate on it that has
not failed; the bound is monotone. If at most `j` certificates have failed, the true bound is at most `Φ^[j](σ)`. -/
theorem redundant_holds {Φ : (T → ℝ) → ℝ} (hΦ : Monotone Φ) {j : ℕ} {σ failed : Finset S} (hf : failed ⊆ σ)
    (hj : failed.card ≤ j) {x : T → ℝ} (hbase : ∀ t, x t ≤ base t) (hcert : ∀ s ∈ σ, s ∉ failed → x (term s) ≤ val s) :
    Φ x ≤ redundant term val base Φ j σ := by
  refine (hΦ fun t => le_termValue_iff.mpr ⟨hbase t, fun s hs ht => ?_⟩).trans
    (le_sup' (fun D => Φ (termValue term val base (σ \ D))) (mem_filter.mpr ⟨mem_powerset.mpr hf, hj⟩))
  rw [mem_sdiff] at hs
  exact ht ▸ hcert s hs.1 hs.2

/-- (helper) Of more than `j + 1` safeguards on one term, the one with the largest certificate changes no value of any
term, whichever `j` certificates are dropped. -/
theorem erase_same {σ : Finset S} {t : T} {j : ℕ} (hcard : j + 1 < (σ.filter fun s => term s = t).card) {s₀ : S}
    (hs₀ : s₀ ∈ σ.filter fun s => term s = t) (hmax : ∀ s ∈ σ.filter fun s => term s = t, val s ≤ val s₀)
    {D : Finset S} (hD : D.card ≤ j) :
    termValue term val base (σ.erase s₀ \ D) = termValue term val base (σ \ D) := by
  funext u
  refine le_antisymm (le_termValue_iff.mpr ⟨(le_termValue_iff.mp le_rfl).1, fun s hs hu => ?_⟩)
    (termValue_anti (sdiff_subset_sdiff (erase_subset _ _) subset_rfl) u)
  rw [mem_sdiff] at hs
  by_cases h : s = s₀
  · subst h
    have ht : term s = t := (mem_filter.mp hs₀).2
    -- some other safeguard on the term is not dropped
    obtain ⟨r, hr⟩ : (((σ.filter fun s => term s = t).erase s) \ D).Nonempty := by
      rw [← card_pos]
      have h1 := le_card_sdiff D ((σ.filter fun s => term s = t).erase s)
      rw [card_erase_of_mem hs₀] at h1
      omega
    rw [mem_sdiff, mem_erase, mem_filter] at hr
    obtain ⟨⟨hne, hrσ, hrt⟩, hrD⟩ := hr
    refine (le_termValue_iff.mp le_rfl).2 r (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hrσ⟩, hrD⟩)
      (hrt.trans (ht.symm.trans hu)) |>.trans (hmax r (mem_filter.mpr ⟨hrσ, hrt⟩))
  · exact (le_termValue_iff.mp le_rfl).2 s (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h, hs.1⟩, hs.2⟩) hu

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
  intro σ σ' hsub hsame ⟨h1, h2, h3⟩
  refine ⟨fun r => (sum_le_sum_of_subset_of_nonneg hsub fun s _ _ => hc r s).trans (h1 r), fun q => ?_,
    hOk σ σ' hsub h3⟩
  have := hsame ∅ (by simp)
  rw [sdiff_empty, sdiff_empty] at this
  rw [this]
  exact h2 q

/-- (helper) Every feasible configuration has a feasible part with at most `j + 1` safeguards on each term, the same
value of every term whichever `j` certificates are dropped, and no larger cost. -/
theorem thin (j : ℕ) {Feas : Finset S → Prop} (hF : Thrift term val base j Feas) {c : S → ℝ} (hc : ∀ s, 0 ≤ c s)
    {σ : Finset S} (hσ : Feas σ) : ∃ σ' ⊆ σ, Feas σ' ∧ (∀ t, (σ'.filter fun s => term s = t).card ≤ j + 1) ∧
      (∀ D : Finset S, D.card ≤ j → termValue term val base (σ' \ D) = termValue term val base (σ \ D)) ∧
      ∑ s ∈ σ', c s ≤ ∑ s ∈ σ, c s := by
  induction σ using Finset.strongInduction with
  | H σ ih =>
    by_cases h : ∀ t, (σ.filter fun s => term s = t).card ≤ j + 1
    · exact ⟨σ, subset_rfl, hσ, h, fun _ _ => rfl, le_rfl⟩
    · push Not at h
      obtain ⟨t, ht⟩ := h
      obtain ⟨s₀, hs₀, hmax⟩ := (σ.filter fun s => term s = t).exists_max_image val (card_pos.mp (by omega))
      have hmem : s₀ ∈ σ := (mem_filter.mp hs₀).1
      have hsame := fun (D : Finset S) (hD : D.card ≤ j) =>
        erase_same (base := base) ht hs₀ hmax hD
      obtain ⟨σ', h1, h2, h3, h4, h5⟩ :=
        ih _ (erase_ssubset hmem) (hF σ _ (erase_subset _ _) hsame hσ)
      refine ⟨σ', h1.trans (erase_subset _ _), h2, h3, fun D hD => (h4 D hD).trans (hsame D hD), h5.trans ?_⟩
      exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun s _ _ => hc s

/-- (helper) The bound with `j` certificates dropped depends on the values of the terms alone. -/
theorem redundant_congr (Φ : (T → ℝ) → ℝ) {j : ℕ} {σ σ' : Finset S}
    (h : ∀ D : Finset S, D.card ≤ j → termValue term val base (σ' \ D) = termValue term val base (σ \ D)) :
    redundant term val base Φ j σ' = redundant term val base Φ j σ := by
  have hle : ∀ ρ ρ' : Finset S, (∀ D : Finset S, D.card ≤ j →
      termValue term val base (ρ' \ D) = termValue term val base (ρ \ D)) →
      redundant term val base Φ j ρ' ≤ redundant term val base Φ j ρ := by
    intro ρ ρ' h
    refine sup'_le _ _ fun D hD => ?_
    obtain ⟨_, hDj⟩ := mem_filter.mp hD
    have h1 : ρ \ D = ρ \ (D ∩ ρ) := by ext s; simp only [mem_sdiff, mem_inter]; tauto
    rw [h D hDj, h1]
    exact le_sup' (fun D => Φ (termValue term val base (ρ \ D)))
      (mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, (card_le_card inter_subset_left).trans hDj⟩)
  exact le_antisymm (hle σ σ' h) (hle σ' σ fun D hD => (h D hD).symm)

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
  classical
  have := Fintype.ofFinite S
  constructor
  · obtain ⟨σ₀, hσ₀⟩ := hne
    obtain ⟨σ, hσ, hmin⟩ := (univ.filter Feas).exists_min_image
      (fun σ => toLex (redundant term val base Φ j σ, ∑ s ∈ σ, c s)) ⟨σ₀, by simp [hσ₀]⟩
    obtain ⟨σ', hsub, h1, h2, h3, h4⟩ := thin (base := base) (term := term) (val := val) j hF hc (mem_filter.mp hσ).2
    refine ⟨σ', ⟨h1, fun ρ hρ => ?_⟩, h2⟩
    have hle := hmin ρ (by simp [hρ])
    rw [Prod.Lex.toLex_le_toLex] at hle
    rw [redundant_congr Φ h3]
    rcases hle with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h4.trans h'⟩
  · intro hpos σ hσ t
    by_contra hcard
    push Not at hcard
    obtain ⟨s₀, hs₀, hmax⟩ := (σ.filter fun s => term s = t).exists_max_image val (card_pos.mp (by omega))
    have hmem : s₀ ∈ σ := (mem_filter.mp hs₀).1
    have hsame := fun (D : Finset S) (hD : D.card ≤ j) => erase_same (base := base) hcard hs₀ hmax hD
    have h1 := hσ.2 _ (hF σ _ (erase_subset _ _) hsame hσ.1)
    rw [redundant_congr Φ hsame] at h1
    have h2 := sum_erase_add σ c hmem
    rcases h1 with h | ⟨_, h⟩
    · exact lt_irrefl _ h
    · linarith [hpos s₀]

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
  have h := redundancy_count (base := base) (term := term) (val := val) Φ 0 hF hc hne
  have h0 : redundant term val base Φ 0 = fun σ => Φ (termValue term val base σ) := funext fun σ => redundant_zero Φ σ
  rwa [h0] at h

/-- (definition) The configuration that a choice of one level or none for each term installs. -/
def ofChoice [Fintype S] (term : S → T) (g : T → Option S) : Finset S := univ.filter fun s => g (term s) = some s

/-- **A search over one level or none for each term (Proposition 10.33(d)).** Under the premises of `one_per_term`,
with `S` the set `𝓛` of levels and `T` the set `𝓣` of moved terms, some configuration of least bound and then of least
cost is one of the choices of a level or none for each term, and there are `(|𝓛| + 1) ^ |𝓣|` choices. -/
theorem one_level_search [Fintype S] [Fintype T] (Φ : (T → ℝ) → ℝ) {Feas : Finset S → Prop}
    (hF : Thrift term val base 0 Feas) {c : S → ℝ} (hc : ∀ s, 0 ≤ c s) (hne : ∃ σ, Feas σ) :
    (∃ g : T → Option S, LeastOfLeastCost Feas (fun σ => Φ (termValue term val base σ)) c (ofChoice term g)) ∧
      Fintype.card (T → Option S) = (Fintype.card S + 1) ^ Fintype.card T := by
  refine ⟨?_, by simp⟩
  obtain ⟨σ, hσ, h1⟩ := (one_per_term (base := base) (term := term) (val := val) Φ hF hc hne).1
  refine ⟨fun t => if h : (σ.filter fun s => term s = t).Nonempty then some h.choose else none, ?_⟩
  suffices h : ofChoice term
      (fun t => if h : (σ.filter fun s => term s = t).Nonempty then some h.choose else none) = σ by
    rw [h]; exact hσ
  ext s
  simp only [ofChoice, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    split at h
    · rename_i hn
      have h2 := hn.choose_spec
      rw [Option.some.injEq] at h
      rw [h] at h2
      exact (mem_filter.mp h2).1
    · simp at h
  · intro hs
    have hn : (σ.filter fun r => term r = term s).Nonempty := ⟨s, by simp [hs]⟩
    rw [dite_eq_left hn, Option.some.injEq]
    exact card_le_one.mp (h1 (term s)) _ hn.choose_spec _ (by simp [hs])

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
  have h : 1 / (1 + gap) * (L₀ / (Φs + U)) ≤ L₀ / ((1 + gap) * Φs + U) := by
    rw [div_mul_div_comm, one_mul]
    exact div_le_div_of_nonneg_left hL (by nlinarith [mul_nonneg hgap hΦ]) (by nlinarith [mul_nonneg hgap hU])
  exact ⟨by ring, h, Nat.floor_le_floor h⟩

/-- **A block whose options did not change keeps its frontier (Proposition 10.33(b)).** The frontier of a block, as the
advice computes it (`Veil.Advise.front`), reads the costs and values of that block's options alone. -/
theorem frontier_kept {β : Type*} {X : β → Type*} [∀ b, Fintype (X b)] {V : β → Type*} [∀ b, Preorder (V b)]
    {M : Type*} [Preorder M] (c c' : ∀ b, X b → M) (v v' : ∀ b, X b → V b) (b : β) (hc : ∀ x, c b x = c' b x)
    (hv : ∀ x, v b x = v' b x) : front c v b = front c' v' b := by
  unfold front Dom
  rw [funext hc, funext hv]

/-- (definition) **A certified value rounded up to the grid of ratio `K₀`**: the least of `1, 1/K₀, 1/K₀², …` that is at
least `x`, for `0 < x ≤ 1`. -/
noncomputable def gridUp (K₀ x : ℝ) : ℝ := (K₀⁻¹) ^ ⌊Real.logb K₀ (1 / x)⌋₊

/-- **Rounding up keeps a certificate valid, and moves it by a factor at most `K₀` (Proposition 10.33(d)).** -/
theorem gridUp_spec {K₀ x : ℝ} (hK : 1 < K₀) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ≤ gridUp K₀ x ∧ gridUp K₀ x ≤ K₀ * x ∧ gridUp K₀ x ∈ Set.Icc (0 : ℝ) 1 := by
  have hK0 : 0 < K₀ := by linarith
  have hlog : 0 ≤ Real.logb K₀ (1 / x) := Real.logb_nonneg hK (by rw [le_div_iff₀ hx0]; linarith)
  have h1 : K₀ ^ ⌊Real.logb K₀ (1 / x)⌋₊ ≤ 1 / x := by
    rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le hK (by positivity)]
    exact Nat.floor_le hlog
  have h2 : 1 / x < K₀ ^ (⌊Real.logb K₀ (1 / x)⌋₊ + 1) := by
    rw [← Real.rpow_natCast, ← Real.logb_lt_iff_lt_rpow hK (by positivity)]
    push_cast
    exact Nat.lt_floor_add_one _
  have hpow : 0 < K₀ ^ ⌊Real.logb K₀ (1 / x)⌋₊ := by positivity
  unfold gridUp
  rw [inv_pow]
  refine ⟨?_, ?_, by positivity, ?_⟩
  · rw [le_inv_comm₀ hx0 hpow, ← one_div]; exact h1
  · rw [inv_le_iff_one_le_mul₀ hpow]
    rw [div_lt_iff₀ hx0, pow_succ] at h2
    nlinarith
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ hK.le)

/-- (helper) Exact terms give an exact route. -/
theorem factor_one {τ : Type*} (f : Route τ) : f.factor (fun _ => (1 : ℝ)) = 1 := by
  induction f with
  | term i => rfl
  | mul f g hf hg => simp [Route.factor, hf, hg]
  | either f g hf hg => simp [Route.factor, hf, hg]
  | seats f k hf => simp [Route.factor, hf]

/-- **Rounded values keep every route's bound valid, within `K_Φ` with every factor `K₀` (Proposition 10.33(d)).** -/
theorem grid_route {τ : Type*} {K₀ : ℝ} (hK : 1 < K₀) {x : τ → ℝ} (hx0 : ∀ i, 0 < x i) (hx1 : ∀ i, x i ≤ 1)
    (f : Route τ) : f.eval x ≤ f.eval (fun i => gridUp K₀ (x i)) ∧
      f.eval (fun i => gridUp K₀ (x i)) ≤ f.factor (fun _ => K₀) * f.eval x := by
  have hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 := fun i => ⟨(hx0 i).le, hx1 i⟩
  have hg := fun i => gridUp_spec hK (hx0 i) (hx1 i)
  refine ⟨?_, route_ratio (fun i => (hg i).2.2) hx (fun _ => hK.le) (fun i => (hg i).2.1) f⟩
  have h1 := route_ratio (K := fun _ => (1 : ℝ)) hx (fun i => (hg i).2.2) (fun _ => le_rfl)
    (fun i => by rw [one_mul]; exact (hg i).1) f
  rwa [factor_one, one_mul] at h1

/-- **How many values the grid leaves (Proposition 10.33(d)).** A certificate at least its clean-record value at the
same count is at least `1 − exp(−z/N) ≥ z/(N + z)`, with `z = ln(1/δ)`; and the values from `z/(N + z)` to `1`,
rounded up to the grid of ratio `K₀`, are at most `1 + ln((N + z)/z)/ln K₀` in number. -/
theorem grid_count {K₀ z N : ℝ} (hK : 1 < K₀) (hz : 0 < z) (hN : 0 < N) :
    z / (N + z) ≤ 1 - Real.exp (-z / N) ∧
      (gridUp K₀ '' Set.Icc (z / (N + z)) 1).Finite ∧
      ((gridUp K₀ '' Set.Icc (z / (N + z)) 1).ncard : ℝ) ≤ 1 + Real.log ((N + z) / z) / Real.log K₀ := by
  have hNz : 0 < N + z := by linarith
  have hlow : 0 < z / (N + z) := by positivity
  have hinv : 1 / (z / (N + z)) = (N + z) / z := by rw [one_div_div]
  set m := ⌊Real.logb K₀ ((N + z) / z)⌋₊ with hm
  have hsub : gridUp K₀ '' Set.Icc (z / (N + z)) 1 ⊆ ((range (m + 1)).image fun n => (K₀⁻¹) ^ n : Finset ℝ) := by
    rintro _ ⟨x, ⟨h1, _⟩, rfl⟩
    rw [coe_image]
    refine ⟨⌊Real.logb K₀ (1 / x)⌋₊, ?_, rfl⟩
    have hx : 0 < x := hlow.trans_le h1
    rw [mem_coe, mem_range, Nat.lt_succ_iff, hm, ← hinv]
    exact Nat.floor_le_floor (Real.logb_le_logb_of_le hK (by positivity) (one_div_le_one_div_of_le hlow h1))
  have hnn : 0 ≤ Real.logb K₀ ((N + z) / z) := Real.logb_nonneg hK (by rw [le_div_iff₀ hz]; linarith)
  refine ⟨?_, (finite_toSet _).subset hsub, ?_⟩
  · have h1 : Real.exp (-z / N) ≤ N / (N + z) := by
      rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      have h2 := Real.add_one_le_exp (z / N)
      have h3 : (N + z) / N = z / N + 1 := by field_simp; ring
      linarith
    have h4 : N / (N + z) = 1 - z / (N + z) := by field_simp; ring
    linarith
  · have h1 : (gridUp K₀ '' Set.Icc (z / (N + z)) 1).ncard ≤ m + 1 := by
      calc _ ≤ (((range (m + 1)).image fun n => (K₀⁻¹) ^ n : Finset ℝ) : Set ℝ).ncard :=
            Set.ncard_le_ncard hsub (finite_toSet _)
        _ = ((range (m + 1)).image fun n => (K₀⁻¹) ^ n).card := Set.ncard_coe_finset _
        _ ≤ m + 1 := card_image_le.trans (card_range _).le
    calc ((gridUp K₀ '' Set.Icc (z / (N + z)) 1).ncard : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast h1
      _ ≤ _ := by
        have := Nat.floor_le hnn
        rw [Real.logb] at this
        rw [hm, Real.logb]
        linarith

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
  have hS : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hK1 : 0 < K₀ - 1 := by linarith
  have hu : 0 < step S K₀ B := by unfold step; positivity
  have hr : ∀ σ : ∀ s, X s, (roundCost c (step S K₀ B) σ : ℝ) * step S K₀ B ≤ cfgCost c σ ∧
      cfgCost c σ ≤ (roundCost c (step S K₀ B) σ : ℝ) * step S K₀ B + (K₀ - 1) * B := by
    intro σ
    have h := AdviseProps.round_cost_bicriteria (univ : Finset S) (fun s => c s (σ s)) hu
    have h1 : (Fintype.card S : ℝ) * step S K₀ B = (K₀ - 1) * B := by unfold step; field_simp
    rw [← sum_mul, card_univ, h1] at h
    unfold roundCost cfgCost
    push_cast
    exact h
  refine ⟨by unfold step; field_simp, fun σ hσ hc => hmin σ hσ ((hr σ).1.trans hc), ?_⟩
  have := (hr σr).2
  linarith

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
  intro m list
  have hK0 : 0 < K₀ := by linarith
  have hcm : 0 < cmax := hc₀.trans_le hle
  have hnn : 0 ≤ Real.logb K₀ (cmax / c₀) := Real.logb_nonneg hK (by rw [le_div_iff₀ hc₀]; linarith)
  refine ⟨fun σ => ?_, ?_⟩
  · rcases (hc σ).eq_or_lt with h | h
    · exact ⟨out 0, Set.mem_insert _ _, h0.2 σ h.symm, by rw [h0.1, ← h]; simp⟩
    · -- the least grid budget at least the cost
      have h1 := hlow σ h
      set n := ⌈Real.logb K₀ (c σ / c₀)⌉₊ with hn
      have hnn' : 0 ≤ Real.logb K₀ (c σ / c₀) := Real.logb_nonneg hK (by rw [le_div_iff₀ hc₀]; linarith)
      have h2 : c σ ≤ c₀ * K₀ ^ n := by
        have : c σ / c₀ ≤ K₀ ^ n := by
          rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow hK (by positivity)]
          exact Nat.le_ceil _
        rw [div_le_iff₀ hc₀] at this
        linarith
      have h3 : c₀ * K₀ ^ n ≤ K₀ * c σ := by
        have : K₀ ^ n < K₀ * (c σ / c₀) := by
          have h4 := Nat.ceil_lt_add_one hnn'
          rw [← hn] at h4
          rw [← Real.rpow_natCast, ← Real.lt_logb_iff_rpow_lt hK (by positivity),
            Real.logb_mul hK0.ne' (by positivity), Real.logb_self_eq_one hK]
          linarith
        have h5 : K₀ * (c σ / c₀) * c₀ = K₀ * c σ := by field_simp
        nlinarith
      have hnm : n ≤ m := Nat.ceil_le_ceil (Real.logb_le_logb_of_le hK (by positivity)
        (div_le_div_of_nonneg_right (hhigh σ) hc₀.le))
      obtain ⟨h6, h7⟩ := hB (c₀ * K₀ ^ n) (by positivity)
      refine ⟨out (c₀ * K₀ ^ n), Set.mem_insert_of_mem _ ?_, h7 σ h2, ?_⟩
      · exact ⟨n, hnm, rfl⟩
      · calc c (out (c₀ * K₀ ^ n)) ≤ K₀ * (c₀ * K₀ ^ n) := h6
          _ ≤ K₀ * (K₀ * c σ) := mul_le_mul_of_nonneg_left h3 hK0.le
          _ = K₀ ^ 2 * c σ := by ring
  · have := Nat.ceil_lt_add_one hnn
    rw [Real.logb] at this
    simp only [m, Real.logb]
    linarith

/-- **With unit costs a fine grid of costs is exact (Proposition 10.33(d)).** For whole costs, `K₀ − 1 < 1/B` and a
cost at most `K₀ B` give a cost at most `B`. So a scheme polynomial in `1/(K₀ − 1)` on every circumstance would decide
the problem of Proposition 10.32(a); that this needs P = NP is not formalized. -/
theorem unit_costs_exact {n B : ℕ} (hB : 0 < B) {K₀ : ℝ} (hK : K₀ - 1 < 1 / B) (h : (n : ℝ) ≤ K₀ * B) : n ≤ B := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  rw [lt_div_iff₀ hB'] at hK
  have : (n : ℝ) < B + 1 := by linarith
  exact Nat.lt_succ_iff.mp (by exact_mod_cast this)

end Hardness

end Veil.AdviceRest
