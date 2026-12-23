/- veil: release 57, the greedy choice within a budget (Proposition 10.29(c)). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/GreedyBudget.lean` repeats every statement word for word. Helper
lemmas carry docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof
with `sorry`.
-/
import Mathlib
import Veil.AdviseProps

/-!
# Veil.GreedyBudget: what a greedy choice of safeguards removes within a budget (Proposition 10.29(c))

Safeguards are on or off, and `f I` is what the set `I` of them is worth: in Section 5, `removed Φ I = Φ ∅ − Φ I`, the
bound removed, for the bound `Φ I` with `I` installed. `c x > 0` is the cost of `x`, costs add, and `B` is the budget.

1. `removed_submodular_iff`: the bound removed is submodular exactly when every two safeguards are substitutes,
   whatever else is installed.
2. The greedy choice as a program runs it. `Run`: at each step the most gain per unit of cost among the safeguards
   that still fit, ties broken in any way. `run_exists`, `run_affordable`: it ends, within the budget. `Pass`,
   `pass_is_run`: one pass that drops what does not fit, as Khuller, Moss, and Naor state it, ends where a run ends.
3. `greedy_or_single`: the better of the greedy choice and the best single safeguard is worth at least `(1 − 1/e)/2`
   of what any set within the budget is worth; `greedy_plus_single`, the two together at least `1 − 1/e` of it, or the
   greedy choice alone all of it.
4. `best_completion_of_three`: the best of the greedy completions of every set of at most three is worth at least `1 −
   1/e` of it. `completions_of_k`: of every set of at most `k`, at least `min(1 − 1/k, 1 − 1/e)`; so pairs already
   give a half, `best_completion_of_two`.
5. The bound: `greedy_removes` and `completions_remove`, for safeguards that are substitutes and never raise the
   bound. `productRoute_substitutes`: so it is on every route of terms that must all fail together, each at the best
   certificate installed for it; `substitutes_sum`: and on sums of such routes.

Premises: every two safeguards are substitutes in every context (or `f` is submodular); no safeguard raises the bound;
every cost is above `0`. The argument is that of the works the paper cites, with one lemma, `run_core`, behind both
guarantees: up to the first step at which the best that the comparison set has left no longer fits, each unit of cost
closes its share of the gap. Not here: that no program of polynomial length does better than `1 − 1/e`; safeguards at
several levels; the count of steps. Controls: `Veil.GreedyBudgetControls`. -/

open Finset

namespace Veil.GreedyBudget

/-! ## 1. The bound removed, and safeguards that are substitutes -/

section Sets
variable {ι : Type*} [DecidableEq ι]

/-- (definition) What the safeguard `x` adds to a set `A` that is installed. -/
def gain (f : Finset ι → ℝ) (A : Finset ι) (x : ι) : ℝ := f (insert x A) - f A

/-- (definition) A set function is submodular. -/
def Submodular (f : Finset ι → ℝ) : Prop := ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-- (definition) **Every two safeguards are substitutes, whatever else is installed (Proposition 10.29).** `Φ I` is the
bound with the set `I` installed. The mixed difference of any two others is at least `0`: each makes the other worth
less. -/
def Substitutes (Φ : Finset ι → ℝ) : Prop :=
  ∀ (I : Finset ι) (x y : ι), x ∉ I → y ∉ I → x ≠ y →
    0 ≤ Φ I - Φ (insert x I) - Φ (insert y I) + Φ (insert x (insert y I))

/-- (definition) The bound removed by the set `I`. -/
def removed (Φ : Finset ι → ℝ) (I : Finset ι) : ℝ := Φ ∅ - Φ I

/-- (helper) Under submodularity the gain of `x` falls as others are installed. -/
theorem gain_antitone {f : Finset ι → ℝ} (hf : Submodular f) {A B : Finset ι} (hAB : A ⊆ B) {x : ι} (hx : x ∉ B) :
    gain f B x ≤ gain f A x := by
  sorry

/-- (helper) Installing a set adds at most the sum of its gains. -/
theorem union_le_gains {f : Finset ι → ℝ} (hf : Submodular f) (G T : Finset ι) (hT : Disjoint G T) :
    f (G ∪ T) - f G ≤ ∑ o ∈ T, gain f G o := by
  sorry

/-- (helper) Pairwise substitutes: the gain of `x` falls as a whole set is added. -/
theorem removed_gain_antitone {Φ : Finset ι → ℝ} (h : Substitutes Φ) {A B : Finset ι} (hAB : A ⊆ B) {x : ι}
    (hx : x ∉ B) : gain (removed Φ) B x ≤ gain (removed Φ) A x := by
  sorry

/-- **Substitutes are submodularity (Proposition 10.29(c)).** With safeguards on or off, the bound removed is a
submodular function of the set installed exactly when every two safeguards are substitutes, whatever else is
installed. -/
theorem removed_submodular_iff (Φ : Finset ι → ℝ) : Submodular (removed Φ) ↔ Substitutes Φ := by
  sorry

end Sets

/-! ## 2. The greedy choice as a run -/

section Greedy
variable {ι : Type*} [DecidableEq ι]

/-- (definition) The cost of a set of safeguards. -/
def cost (c : ι → ℝ) (A : Finset ι) : ℝ := ∑ x ∈ A, c x

/-- (definition) **The greedy choice, as a program runs it (Proposition 10.29(c)).** `Run f c B G G'`: from the set `G`
installed the program ends at `G'`. While some safeguard that is not installed still fits the budget `B`, it takes one
with the most gain per unit of cost among those that fit, ties broken in any way; what no longer fits is skipped. It
stops when nothing fits; it may also stop when nothing that fits gains anything. -/
inductive Run (f : Finset ι → ℝ) (c : ι → ℝ) (B : ℝ) : Finset ι → Finset ι → Prop
  /-- nothing that fits gains anything; in particular, nothing fits -/
  | stop {G : Finset ι} (h : ∀ x ∉ G, cost c G + c x ≤ B → gain f G x ≤ 0) : Run f c B G G
  /-- take a safeguard with the most gain per unit of cost among those that fit -/
  | take {G G' : Finset ι} (x : ι) (hx : x ∉ G) (hfit : cost c G + c x ≤ B)
      (hbest : ∀ y ∉ G, cost c G + c y ≤ B → gain f G y / c y ≤ gain f G x / c x) (h : Run f c B (insert x G) G') :
      Run f c B G G'

/-- (helper) A run only adds. -/
theorem run_subset {f : Finset ι → ℝ} {c : ι → ℝ} {B : ℝ} {G G' : Finset ι} (h : Run f c B G G') : G ⊆ G' := by
  sorry

/-- **A run stays within the budget.** -/
theorem run_affordable {f : Finset ι → ℝ} {c : ι → ℝ} {B : ℝ} {G G' : Finset ι} (h : Run f c B G G')
    (hG : cost c G ≤ B) : cost c G' ≤ B := by
  sorry

/-- **A run exists from every start,** and ends where nothing more fits, when there are finitely many safeguards. -/
theorem run_exists [Fintype ι] (f : Finset ι → ℝ) (c : ι → ℝ) (B : ℝ) (G : Finset ι) :
    ∃ G', Run f c B G G' ∧ ∀ x ∉ G', B < cost c G' + c x := by
  sorry

/-- (definition) The same choice in the form of one pass (Khuller, Moss, and Naor 1999): `U` is what has not been looked
at. The program takes the safeguard of `U` with the most gain per unit of cost, installs it if it fits, and drops it if
not. -/
inductive Pass (f : Finset ι → ℝ) (c : ι → ℝ) (B : ℝ) : Finset ι → Finset ι → Finset ι → Prop
  /-- everything has been looked at -/
  | done {G : Finset ι} : Pass f c B G ∅ G
  /-- the best of `U` fits and is installed -/
  | take {G U G' : Finset ι} (x : ι) (hx : x ∈ U) (hbest : ∀ y ∈ U, gain f G y / c y ≤ gain f G x / c x)
      (hfit : cost c G + c x ≤ B) (h : Pass f c B (insert x G) (U.erase x) G') : Pass f c B G U G'
  /-- the best of `U` does not fit and is dropped -/
  | skip {G U G' : Finset ι} (x : ι) (hx : x ∈ U) (hbest : ∀ y ∈ U, gain f G y / c y ≤ gain f G x / c x)
      (hfit : B < cost c G + c x) (h : Pass f c B G (U.erase x) G') : Pass f c B G U G'

/-- **One pass is a run.** With costs at least `0`, whatever one pass over all safeguards ends at, a run ends at too. So
what is proved of every run holds of both programs. -/
theorem pass_is_run [Fintype ι] {f : Finset ι → ℝ} {c : ι → ℝ} (hc : ∀ x, 0 ≤ c x) {B : ℝ} {G G' : Finset ι}
    (h : Pass f c B G (univ \ G) G') : Run f c B G G' := by
  sorry

/-- (helper) One step with the most gain per unit of cost of all that an affordable set `O` has left closes at least the
share `c_x/B'` of the way to `f O`, with `B'` a budget that covers what `O` has left. -/
theorem best_step {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B) {c : ι → ℝ}
    (hc : ∀ x, 0 < c x) {B' : ℝ} (hB : 0 < B') {O G : Finset ι} (hO : cost c (O \ G) ≤ B') {x : ι}
    (hbest : ∀ o ∈ O \ G, gain f G o / c o ≤ gain f G x / c x) (h0 : 0 ≤ f O - f G) :
    f O - f (insert x G) ≤ Real.exp (-(c x / B')) * (f O - f G) := by
  sorry

/-- (helper) **The one argument behind both guarantees.** From a set `S`, with `O` affordable together with it, a run
ends at least at `f O`, or some safeguard `o` of `O` closes the gap: what the run removes, plus what `o` adds to `S`,
is at least `f S + (1 − 1/e)(f O − f S)`. -/
theorem run_core {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B) {c : ι → ℝ}
    (hc : ∀ x, 0 < c x) {B : ℝ} {O S : Finset ι} (hO : cost c S + cost c (O \ S) ≤ B) {G G' : Finset ι}
    (h : Run f c B G G') (hSG : S ⊆ G)
    (hinv : f O - f G ≤ Real.exp (-((cost c G - cost c S) / (B - cost c S))) * (f O - f S)) :
    f O ≤ f G' ∨ ∃ o ∈ O \ S, f S + (1 - Real.exp (-1)) * (f O - f S) ≤ f G' + gain f S o := by
  sorry

/-- (helper) The same from the start of the run. -/
theorem run_from {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B) {c : ι → ℝ}
    (hc : ∀ x, 0 < c x) {B : ℝ} {O S G' : Finset ι} (hO : cost c S + cost c (O \ S) ≤ B) (h : Run f c B S G') :
    f O ≤ f G' ∨ ∃ o ∈ O \ S, f S + (1 - Real.exp (-1)) * (f O - f S) ≤ f G' + gain f S o := by
  sorry

/-! ## 3. Greedy against the best single safeguard -/

/-- (helper) `1 − 1/e` is a share between `0` and `1`. -/
theorem share_mem : 0 < 1 - Real.exp (-1) ∧ 1 - Real.exp (-1) < 1 := by
  sorry

/-- **Greedy and the best single safeguard together (Proposition 10.29(c)).** Let `f` be submodular, never fall as a
safeguard is added, and be `0` where none is installed, and let every cost be above `0`. Let a run from nothing end at
`G`, and let no single safeguard that fits the budget be worth more than `best`. Then for every set `O` within the
budget, `G` is worth at least `f O`, or `G` and `best` add up to at least `(1 − 1/e) f O`. -/
theorem greedy_plus_single {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B) (h0 : f ∅ = 0)
    {c : ι → ℝ} (hc : ∀ x, 0 < c x) {B : ℝ} {G : Finset ι} (hG : Run f c B ∅ G) {best : ℝ}
    (hbest : ∀ x, c x ≤ B → f {x} ≤ best) (O : Finset ι) (hO : cost c O ≤ B) :
    f O ≤ f G ∨ (1 - Real.exp (-1)) * f O ≤ f G + best := by
  sorry

/-- **The better of the greedy choice and the best single safeguard (Proposition 10.29(c)).** In the same setting it
is worth at least `(1 − 1/e)/2` of what any set within the budget is worth. (Khuller, Moss, and Naor 1999, for
coverage; Krause and Guestrin 2005.) -/
theorem greedy_or_single {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B) (h0 : f ∅ = 0)
    {c : ι → ℝ} (hc : ∀ x, 0 < c x) {B : ℝ} {G : Finset ι} (hG : Run f c B ∅ G) {best : ℝ}
    (hbest : ∀ x, c x ≤ B → f {x} ≤ best) (O : Finset ι) (hO : cost c O ≤ B) :
    (1 - Real.exp (-1)) / 2 * f O ≤ max (f G) best := by
  sorry

/-! ## 4. The greedy completions of every small set -/

/-- (helper) Of a set with at least `k` elements, `k` of them, each taken where it adds the most, leave no other that
adds more than `1/k` of what they are worth together. -/
theorem first_k {f : Finset ι → ℝ} (hf : Submodular f) (O : Finset ι) (k : ℕ) (hk : k ≤ O.card) :
    ∃ S ⊆ O, S.card = k ∧ ∀ y ∈ O \ S, k * gain f S y ≤ f S - f ∅ := by
  sorry

/-- **The greedy completions of every set of at most `k` (Proposition 10.29(c), after Sviridenko 2004).** In the
setting of `greedy_plus_single`, for `k ≥ 1` and any set `O` within the budget there is a set `S` of at most `k` of
its safeguards that every run from `S`, ties broken in any way, completes to at least `min(1 − 1/k, 1 − 1/e)` of `f
O`. -/
theorem completions_of_k {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B) (h0 : f ∅ = 0)
    {c : ι → ℝ} (hc : ∀ x, 0 < c x) {B : ℝ} {k : ℕ} (hk : 1 ≤ k) (O : Finset ι) (hO : cost c O ≤ B) :
    ∃ S ⊆ O, S.card ≤ k ∧ cost c S ≤ B ∧
      ∀ G, Run f c B S G → min (1 - 1 / (k : ℝ)) (1 - Real.exp (-1)) * f O ≤ f G := by
  sorry

/-- **The best of the greedy completions of every set of at most three (Proposition 10.29(c); Sviridenko 2004).** In
the setting of `greedy_plus_single`, let `comp S` be where a run from `S` ends, for every `S` of at most three
safeguards within the budget, and let none of these be worth more than `best`. Then `best` is at least `1 − 1/e` of
what any set within the budget is worth. -/
theorem best_completion_of_three {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B)
    (h0 : f ∅ = 0) {c : ι → ℝ} (hc : ∀ x, 0 < c x) {B : ℝ} (comp : Finset ι → Finset ι)
    (hcomp : ∀ S, S.card ≤ 3 → cost c S ≤ B → Run f c B S (comp S)) {best : ℝ}
    (hbest : ∀ S, S.card ≤ 3 → cost c S ≤ B → f (comp S) ≤ best) (O : Finset ι) (hO : cost c O ≤ B) :
    (1 - Real.exp (-1)) * f O ≤ best := by
  sorry

/-- **Pairs already give a half (beside Proposition 10.29(c)).** The best of the greedy completions of every set of at
most two is at least half of what any set within the budget is worth, more than the `(1 − 1/e)/2` of
`greedy_or_single`. -/
theorem best_completion_of_two {f : Finset ι → ℝ} (hf : Submodular f) (hmono : ∀ A B, A ⊆ B → f A ≤ f B)
    (h0 : f ∅ = 0) {c : ι → ℝ} (hc : ∀ x, 0 < c x) {B : ℝ} (comp : Finset ι → Finset ι)
    (hcomp : ∀ S, S.card ≤ 2 → cost c S ≤ B → Run f c B S (comp S)) {best : ℝ}
    (hbest : ∀ S, S.card ≤ 2 → cost c S ≤ B → f (comp S) ≤ best) (O : Finset ι) (hO : cost c O ≤ B) :
    1 / 2 * f O ≤ best := by
  sorry

/-! ## 5. The bound removed by safeguards that are substitutes -/

/-- (helper) What the premises on the bound give for the bound removed. -/
theorem removed_facts {Φ : Finset ι → ℝ} (hsub : Substitutes Φ) (hΦ : ∀ A B, A ⊆ B → Φ B ≤ Φ A) :
    Submodular (removed Φ) ∧ (∀ A B, A ⊆ B → removed Φ A ≤ removed Φ B) ∧ removed Φ ∅ = 0 := by
  sorry

/-- **Proposition 10.29(c), the greedy choice and the best single safeguard.** Let safeguards be on or off, each at a
cost above `0`. Let `Φ I` be the bound with the set `I` installed; let every two safeguards be substitutes, whatever
else is installed; and let no safeguard raise the bound. Let the greedy choice, by bound removed per unit of cost, end
at `G`, and let `s` be a single safeguard within the budget of least bound. Then the better of `G` and `{s}` removes
at least `(1 − 1/e)/2` of the bound that any configuration `O` within the budget removes. -/
theorem greedy_removes {Φ : Finset ι → ℝ} (hsub : Substitutes Φ) (hΦ : ∀ A B, A ⊆ B → Φ B ≤ Φ A) {c : ι → ℝ}
    (hc : ∀ x, 0 < c x) {B : ℝ} {G : Finset ι} (hG : Run (removed Φ) c B ∅ G) {s : ι}
    (hs : ∀ x, c x ≤ B → Φ {s} ≤ Φ {x}) (O : Finset ι) (hO : cost c O ≤ B) :
    (1 - Real.exp (-1)) / 2 * (Φ ∅ - Φ O) ≤ Φ ∅ - min (Φ G) (Φ {s}) := by
  sorry

/-- **Proposition 10.29(c), the greedy completions of every set of at most three.** In the setting of
`greedy_removes`, the completion of least bound removes at least `1 − 1/e` of the bound that any configuration within
the budget removes. -/
theorem completions_remove {Φ : Finset ι → ℝ} (hsub : Substitutes Φ) (hΦ : ∀ A B, A ⊆ B → Φ B ≤ Φ A) {c : ι → ℝ}
    (hc : ∀ x, 0 < c x) {B : ℝ} (comp : Finset ι → Finset ι)
    (hcomp : ∀ S, S.card ≤ 3 → cost c S ≤ B → Run (removed Φ) c B S (comp S)) {least : ℝ}
    (hleast : ∀ S, S.card ≤ 3 → cost c S ≤ B → least ≤ Φ (comp S)) (O : Finset ι) (hO : cost c O ≤ B) :
    (1 - Real.exp (-1)) * (Φ ∅ - Φ O) ≤ Φ ∅ - least := by
  sorry

/-- **Bounds that add up over routes keep the sign (Proposition 10.29).** A sum of bounds, one for each route, with
weights at least `0`, keeps the safeguards substitutes if they are for each route. -/
theorem substitutes_sum {R : Type*} (routes : Finset R) (w : R → ℝ) (hw : ∀ r ∈ routes, 0 ≤ w r) (Φ : R → Finset ι → ℝ)
    (h : ∀ r ∈ routes, Substitutes (Φ r)) : Substitutes fun I => ∑ r ∈ routes, w r * Φ r I := by
  sorry

/-- (definition) **A route of terms that must all fail together,** each at the best certificate installed for it: with
nothing installed the term `t` stands at `base t`; the safeguard `x` acts on the term `on x`, which it certifies at `v
x`. -/
noncomputable def productRoute {T : Type*} [Fintype T] [DecidableEq T] (base : T → ℝ) (on : ι → T) (v : ι → ℝ)
    (I : Finset ι) : ℝ := ∏ t, (I.filter fun x => on x = t).fold min (base t) v

/-- (helper) Installing `x` moves its own term only, to the better of the two certificates. -/
theorem term_insert {T : Type*} [DecidableEq T] (base : T → ℝ) (on : ι → T) (v : ι → ℝ) (I : Finset ι) {x : ι}
    (hx : x ∉ I) (t : T) : ((insert x I).filter fun x => on x = t).fold min (base t) v =
      if on x = t then min (v x) ((I.filter fun x => on x = t).fold min (base t) v) else
        (I.filter fun x => on x = t).fold min (base t) v := by
  sorry

/-- **Safeguards on a route of terms that must all fail together are substitutes, and none raises the bound (Proposition
10.29(a) and (c)).** So `greedy_removes` and `completions_remove` hold of every such route, and of sums of them. -/
theorem productRoute_substitutes {T : Type*} [Fintype T] [DecidableEq T] (base : T → ℝ) (on : ι → T) (v : ι → ℝ)
    (hb : ∀ t, 0 ≤ base t) (hv : ∀ x, 0 ≤ v x) :
    Substitutes (productRoute base on v) ∧ ∀ A B, A ⊆ B → productRoute base on v B ≤ productRoute base on v A := by
  sorry

end Greedy

end Veil.GreedyBudget
