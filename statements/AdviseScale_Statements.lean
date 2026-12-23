/-
veil: release 52, the advice at the catalog's scale (Propositions 10.32 and 10.34). STATEMENTS, 9 December 2026.
Every proof here is `sorry`. The proof file `Veil/AdviseScale.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.AdviseScale: the advice at the catalog's scale

Two results back the engines of `examples/advise.py` that work at the catalog's scale, beside `Veil.Advise`, which
proves the advice itself optimal.

**The outer approximation (`advise_oa`).** A route's bound is a product of chances,
`w · ∏_{i ∈ A} x i · (1 − ∏_{j ∈ B} (1 − x j))` (`prodRoute`; the last factor is `1` when `B` is empty), monotone
and affine in each term. Its *gain cut* at a point `g` of the box `[lo, 1]` bounds it below at every other point of
the box by `f g` less, for each term, the term's drop below `g` times the largest slope of `f` in that term over the
box below `g` (`gain_cut`). On each term's staircase of values, a drop is a sum of steps, and a configuration takes
exactly the steps down to its own value (`staircase`). So a mixed-integer program whose routes are bounded below by
such cuts, at any finite set of points, is a relaxation of the advice: any lower bound on it is a lower bound on the
bound of every configuration within the budget (`master_le`). The engine stops when the best configuration it found
meets that lower bound; the program is solved in floating point, so that step rests on the solver's tolerances.

**A block built one safeguard at a time (`Unit`).** Options are compared on their keys, (cost, effects), in a partial
order. Adding a safeguard maps each option through each of its levels; when each level's map is monotone (its cost
added, its effect combined into each term by a step nondecreasing in the value so far), the options kept after each
safeguard are exactly the options of all the combinations that no other beats (`front_extend`, `one_at_a_time`).
**How hard the advice is.** Deciding whether the least bound within a budget is `0` is a vertex cover problem, with
every number `0` or `1` (`cover_bound_zero_iff`, `least_zero_iff_cover`), so no algorithm comes within a finite factor
of the least unless P = NP (`no_ratio`). Routes of two terms joined by either-of make the bound removed the edges of a
densest subgraph (`oplus_removed`), and the least-cost tie-break is a set cover (`setcover_bound_zero_iff`). Where the
routes are read-once, a dynamic program over the budget needs only each part's table (`read_once_split`).
-/

open Finset

set_option linter.unusedSectionVars false

namespace Veil.AdviseScale

section Cut

variable {ι : Type*} [DecidableEq ι]

/-- **The either-of factor** over the terms `B`: `1 − ∏_{j ∈ B} (1 − x j)`, the chance that one of them happens, or `1`
when `B` is empty (the `Product` of `examples/advise.py`). -/
noncomputable def eitherOf (B : Finset ι) (x : ι → ℝ) : ℝ :=
  if B.Nonempty then 1 - ∏ j ∈ B, (1 - x j) else 1

/-- **A route as a product of chances**: `w · ∏_{i ∈ A} x i · eitherOf B x`. -/
noncomputable def prodRoute (w : ℝ) (A B : Finset ι) (x : ι → ℝ) : ℝ :=
  w * (∏ i ∈ A, x i) * eitherOf B x

/-- **The slope in a term of `A`** at the point `g`: the route's other factors at `g`, its largest slope in that term
over the box below `g`. -/
noncomputable def slopeA (w : ℝ) (A B : Finset ι) (g : ι → ℝ) (i : ι) : ℝ :=
  w * (∏ k ∈ A.erase i, g k) * eitherOf B g

/-- **The slope in a term of `B`** over the box `[lo, g]`: `A`'s product at `g` times `∏ (1 − lo k)` over `B`'s other
terms, the largest slope in that term over the box. -/
noncomputable def slopeB (w : ℝ) (A B : Finset ι) (g lo : ι → ℝ) (j : ι) : ℝ :=
  w * (∏ k ∈ A, g k) * ∏ k ∈ B.erase j, (1 - lo k)

/-- (helper) A product of factors in `[a, U]`, raised to `b`, rises by at most the sum, over the factors, of each one's
rise times the other factors' bounds `U`. -/
theorem prod_sub_le (s : Finset ι) (a b U : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i)
    (hbU : ∀ i ∈ s, b i ≤ U i) :
    ∏ i ∈ s, b i - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (b i - a i) * ∏ k ∈ s.erase i, U k := by
  sorry

/-- (helper) The either-of factor of chances is a chance. -/
theorem eitherOf_mem (B : Finset ι) (x : ι → ℝ) (h0 : ∀ j ∈ B, 0 ≤ x j) (h1 : ∀ j ∈ B, x j ≤ 1) :
    0 ≤ eitherOf B x ∧ eitherOf B x ≤ 1 := by
  sorry

/-- (helper) The either-of factor is monotone in each term, on chances. -/
theorem eitherOf_mono (B : Finset ι) (x y : ι → ℝ) (hxy : ∀ j ∈ B, x j ≤ y j) (hy1 : ∀ j ∈ B, y j ≤ 1) :
    eitherOf B x ≤ eitherOf B y := by
  sorry

/-- (helper) The either-of factor rises from `m` to `g` by at most the sum, over its terms, of each one's rise times
`∏ (1 − lo k)` over the others, when `lo ≤ m ≤ g ≤ 1`. -/
theorem eitherOf_sub_le (B : Finset ι) (m g lo : ι → ℝ) (hlm : ∀ j ∈ B, lo j ≤ m j) (hmg : ∀ j ∈ B, m j ≤ g j)
    (hg1 : ∀ j ∈ B, g j ≤ 1) :
    eitherOf B g - eitherOf B m ≤ ∑ j ∈ B, (g j - m j) * ∏ k ∈ B.erase j, (1 - lo k) := by
  sorry

/-- **A route of chances is monotone**: with a weight at least `0`, raising terms within `[0, 1]` never lowers it. -/
theorem prodRoute_mono (w : ℝ) (hw : 0 ≤ w) (A B : Finset ι) (x y : ι → ℝ) (h0 : ∀ i, 0 ≤ x i)
    (hxy : ∀ i, x i ≤ y i) (hy1 : ∀ i, y i ≤ 1) :
    prodRoute w A B x ≤ prodRoute w A B y := by
  sorry

/-- **The gain cut is valid.** For a route of chances with a weight at least `0`, and any two points `g` and `v` of
the box `[lo, 1]` (with `lo ≥ 0`): the route at `v` is at least its value at `g`, less, for each term below `g`, the
drop times the route's largest slope in that term over the box below `g` (`slopeA` for a term of `A`, `slopeB` for
a term of `B`). The cut is tight at `v = g`. This is the row `advise_oa` adds at each configuration it proposes. -/
theorem gain_cut (w : ℝ) (hw : 0 ≤ w) (A B : Finset ι) (lo g v : ι → ℝ) (hlo : ∀ i, 0 ≤ lo i)
    (hlv : ∀ i, lo i ≤ v i) (hv1 : ∀ i, v i ≤ 1) (hlg : ∀ i, lo i ≤ g i) (hg1 : ∀ i, g i ≤ 1) :
    prodRoute w A B g - ∑ i ∈ A, slopeA w A B g i * max (g i - v i) 0
      - ∑ j ∈ B, slopeB w A B g lo j * max (g j - v j) 0 ≤ prodRoute w A B v := by
  sorry

/-- (helper) The steps of a staircase down to its `K`-th value, from `g ≤ a 0`, add up to `max (g − a K) 0`. -/
theorem staircase_aux (a : ℕ → ℝ) (ha : Antitone a) (g : ℝ) (hg : g ≤ a 0) (K : ℕ) :
    ∑ k ∈ range K, (if a (k + 1) < g then min (a k) g - a (k + 1) else 0) = max (g - a K) 0 := by
  sorry

/-- **The staircase.** A term's values form a staircase `a 0 > a 1 > ⋯ > a n`, and `y[k] = 1` when the term is at
most `a (k + 1)`. A configuration at the `K`-th value takes exactly the steps down to it, so the cut's steps below a
point `g ≤ a 0`, each `min (a k) g − a (k + 1)` where `a (k + 1) < g`, add up to the drop `max (g − a K) 0`. -/
theorem staircase (a : ℕ → ℝ) (ha : StrictAnti a) {n K : ℕ} (hK : K ≤ n) {g : ℝ} (hg : g ≤ a 0) :
    ∑ k ∈ range n, (if a (k + 1) < g then min (a k) g - a (k + 1) else 0) * (if a K ≤ a (k + 1) then 1 else 0)
      = max (g - a K) 0 := by
  sorry

/-- **The slope of a route in a term**: its slope as a term of `A`, and as a term of `B`. -/
noncomputable def slope (w : ℝ) (A B : Finset ι) (g lo : ι → ℝ) (t : ι) : ℝ :=
  (if t ∈ A then slopeA w A B g t else 0) + (if t ∈ B then slopeB w A B g lo t else 0)

/-- **The coefficient of `y[t, k]`** in the gain cut at `g`: the slope in `t` times the step from `a t k` to
`a t (k + 1)` that lies below `g t`. -/
noncomputable def cutCoef (w : ℝ) (A B : Finset ι) (g lo : ι → ℝ) (a : ι → ℕ → ℝ) (t : ι) (k : ℕ) : ℝ :=
  slope w A B g lo t * (if a t (k + 1) < g t then min (a t k) (g t) - a t (k + 1) else 0)

/-- **The cut, on the staircases.** Each term `t` takes one of the values `a t 0 > ⋯ > a t (n t)`, the least at least
`lo t ≥ 0`, the greatest at most `1`. For a configuration at the values `a t (K t)` and `y` its staircase indicators,
the gain cut at any `g` of the box, written as `advise_oa` writes it (`cutCoef`), holds. -/
theorem cut_valid [Fintype ι] (w : ℝ) (hw : 0 ≤ w) (A B : Finset ι) (a : ι → ℕ → ℝ) (ha : ∀ t, StrictAnti (a t))
    (n : ι → ℕ) (K : ι → ℕ) (hK : ∀ t, K t ≤ n t) (lo g : ι → ℝ) (hlo0 : ∀ t, 0 ≤ lo t)
    (hlo : ∀ t, lo t ≤ a t (n t)) (htop : ∀ t, a t 0 ≤ 1) (hlg : ∀ t, lo t ≤ g t) (hg : ∀ t, g t ≤ a t 0) :
    prodRoute w A B g - ∑ t, ∑ k ∈ range (n t), cutCoef w A B g lo a t k * (if a t (K t) ≤ a t (k + 1) then 1 else 0)
      ≤ prodRoute w A B (fun t => a t (K t)) := by
  sorry

/-- **The staircase indicators fall along the staircase**: a configuration at or below `a (k + 2)` is at or below
`a (k + 1)`, so the rows `y[t, k + 1] ≤ y[t, k]` of `advise_oa` hold at every configuration's indicators. -/
theorem staircase_ind_antitone (a : ℕ → ℝ) (ha : StrictAnti a) (K k : ℕ) :
    (if a K ≤ a (k + 2) then (1 : ℝ) else 0) ≤ if a K ≤ a (k + 1) then 1 else 0 := by
  sorry

/-- **The program `advise_oa` solves is a relaxation.** Each route is a product of chances with a weight at least `0`;
each term's values form a staircase within `[0, 1]`; the cut points `Gs` lie in the box. A point of the program is a
configuration within the budget, staircase variables `y` at most its indicators (the rows linking `y` to the options
chosen), route values `F` that meet every cut at every point of `Gs`, and any other rows `Rows` that hold at each
configuration's own indicators and route values (that `y` falls along each staircase, `staircase_ind_antitone`; a
threshold's cap on its route, for a configuration that meets it); `Φ` is the objective of the route values (the sum
over classes of each class's worst route). Then any lower bound `L` on the program's objective is at most the
objective of every configuration within the budget: the program's optimum is at most the advice's. -/
theorem master_le {R Cfg : Type*} [Fintype ι] (a : ι → ℕ → ℝ) (ha : ∀ t, StrictAnti (a t)) (n : ι → ℕ)
    (lo : ι → ℝ) (hlo0 : ∀ t, 0 ≤ lo t) (hlo : ∀ t, lo t ≤ a t (n t)) (htop : ∀ t, a t 0 ≤ 1)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (A B : R → Finset ι)
    (Gs : Finset (ι → ℝ)) (hG : ∀ g ∈ Gs, ∀ t, lo t ≤ g t ∧ g t ≤ a t 0)
    (K : Cfg → ι → ℕ) (hK : ∀ σ t, K σ t ≤ n t) (Budget : Cfg → Prop) (Φ : (R → ℝ) → ℝ) (L : ℝ)
    (Rows : Cfg → (ι → ℕ → ℝ) → (R → ℝ) → Prop)
    (hRows : ∀ σ, Budget σ → Rows σ (fun t k => if a t (K σ t) ≤ a t (k + 1) then 1 else 0)
      (fun r => prodRoute (w r) (A r) (B r) (fun t => a t (K σ t))))
    (hL : ∀ σ (y : ι → ℕ → ℝ) (F : R → ℝ), Budget σ → Rows σ y F →
      (∀ t k, y t k ≤ if a t (K σ t) ≤ a t (k + 1) then 1 else 0) →
      (∀ r, ∀ g ∈ Gs, prodRoute (w r) (A r) (B r) g
          - ∑ t, ∑ k ∈ range (n t), cutCoef (w r) (A r) (B r) g lo a t k * y t k ≤ F r) →
      L ≤ Φ F)
    (σ : Cfg) (hσ : Budget σ) :
    L ≤ Φ (fun r => prodRoute (w r) (A r) (B r) (fun t => a t (K σ t))) := by
  sorry

/-- **The stopping rule certifies the gap.** Under `master_le`'s premises, a configuration within the budget whose
objective is within `ε` of a lower bound `L` on the program is within `ε` of every configuration within the budget. -/
theorem oa_gap {R Cfg : Type*} [Fintype ι] (a : ι → ℕ → ℝ) (ha : ∀ t, StrictAnti (a t)) (n : ι → ℕ)
    (lo : ι → ℝ) (hlo0 : ∀ t, 0 ≤ lo t) (hlo : ∀ t, lo t ≤ a t (n t)) (htop : ∀ t, a t 0 ≤ 1)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) (A B : R → Finset ι)
    (Gs : Finset (ι → ℝ)) (hG : ∀ g ∈ Gs, ∀ t, lo t ≤ g t ∧ g t ≤ a t 0)
    (K : Cfg → ι → ℕ) (hK : ∀ σ t, K σ t ≤ n t) (Budget : Cfg → Prop) (Φ : (R → ℝ) → ℝ) (L : ℝ)
    (Rows : Cfg → (ι → ℕ → ℝ) → (R → ℝ) → Prop)
    (hRows : ∀ σ, Budget σ → Rows σ (fun t k => if a t (K σ t) ≤ a t (k + 1) then 1 else 0)
      (fun r => prodRoute (w r) (A r) (B r) (fun t => a t (K σ t))))
    (hL : ∀ σ (y : ι → ℕ → ℝ) (F : R → ℝ), Budget σ → Rows σ y F →
      (∀ t k, y t k ≤ if a t (K σ t) ≤ a t (k + 1) then 1 else 0) →
      (∀ r, ∀ g ∈ Gs, prodRoute (w r) (A r) (B r) g
          - ∑ t, ∑ k ∈ range (n t), cutCoef (w r) (A r) (B r) g lo a t k * y t k ≤ F r) →
      L ≤ Φ F)
    (σ₀ : Cfg) (ε : ℝ) (h₀ : Φ (fun r => prodRoute (w r) (A r) (B r) (fun t => a t (K σ₀ t))) ≤ L + ε)
    (σ : Cfg) (hσ : Budget σ) :
    Φ (fun r => prodRoute (w r) (A r) (B r) (fun t => a t (K σ₀ t)))
      ≤ Φ (fun r => prodRoute (w r) (A r) (B r) (fun t => a t (K σ t))) + ε := by
  sorry

end Cut

section Build

variable {κ : Type*} [PartialOrder κ] [DecidableEq κ]

open Classical in
/-- **The options kept**: those of a finite set of keys (cost, effects) that no other one beats (the frontier of
`Veil.Advise.front`, on keys). -/
noncomputable def keep (S : Finset κ) : Finset κ :=
  S.filter fun x => ∀ y ∈ S, y ≤ x → x ≤ y

/-- **One more safeguard**: every option mapped through every level of the next safeguard. A level is a map on keys:
it adds its cost, and combines its effect into each term. -/
def grow (S : Finset κ) (L : Finset (κ → κ)) : Finset κ :=
  S.biUnion fun x => L.image fun f => f x

/-- **Every combination**: the block's options, all at once, from the start `S`. -/
def buildAll (S : Finset κ) : List (Finset (κ → κ)) → Finset κ
  | [] => S
  | L :: Ls => buildAll (grow S L) Ls

/-- **One safeguard at a time**: the options kept, then grown by the next safeguard, kept again, and so on. -/
noncomputable def buildKeep (S : Finset κ) : List (Finset (κ → κ)) → Finset κ
  | [] => keep S
  | L :: Ls => buildKeep (grow (keep S) L) Ls

open Classical in
/-- (helper) Membership in the options kept. -/
theorem mem_keep (S : Finset κ) (x : κ) : x ∈ keep S ↔ x ∈ S ∧ ∀ y ∈ S, y ≤ x → x ≤ y := by
  sorry

/-- (helper) The options kept are options. -/
theorem keep_subset (S : Finset κ) : keep S ⊆ S := by
  sorry

/-- (helper) Every option is beaten or matched by one kept. -/
theorem keep_covers (S : Finset κ) : ∀ x ∈ S, ∃ y ∈ keep S, y ≤ x := by
  sorry

/-- (helper) Growing keeps inclusion. -/
theorem grow_subset {S T : Finset κ} (L : Finset (κ → κ)) (h : S ⊆ T) : grow S L ⊆ grow T L := by
  sorry

/-- (helper) With monotone levels, growing keeps covering: if every option of `T` is beaten or matched by one of `S`,
the same holds after the next safeguard. -/
theorem grow_covers {S T : Finset κ} (L : Finset (κ → κ)) (hL : ∀ f ∈ L, Monotone f)
    (h : ∀ x ∈ T, ∃ y ∈ S, y ≤ x) : ∀ x ∈ grow T L, ∃ y ∈ grow S L, y ≤ x := by
  sorry

/-- (helper) A part that covers the whole keeps the same options. -/
theorem keep_eq_of_covers {S T : Finset κ} (hST : S ⊆ T) (h : ∀ x ∈ T, ∃ y ∈ S, y ≤ x) : keep T = keep S := by
  sorry

/-- **A block extended by one safeguard.** When each level of the safeguard is a monotone map on keys, the options no
other beats among the frontier so far, grown by the safeguard, are those no other beats among all the options so
far, grown by it: an option beaten before is beaten, under every level, by the one that beat it. -/
theorem front_extend (S : Finset κ) (L : Finset (κ → κ)) (hL : ∀ f ∈ L, Monotone f) :
    keep (grow S L) = keep (grow (keep S) L) := by
  sorry

/-- (helper) Every combination, from a part that covers the start, covers every combination from the start. -/
theorem buildAll_covers (Ls : List (Finset (κ → κ))) (hLs : ∀ L ∈ Ls, ∀ f ∈ L, Monotone f) :
    ∀ {S T : Finset κ}, S ⊆ T → (∀ x ∈ T, ∃ y ∈ S, y ≤ x) →
      buildAll S Ls ⊆ buildAll T Ls ∧ ∀ x ∈ buildAll T Ls, ∃ y ∈ buildAll S Ls, y ≤ x := by
  sorry

/-- (helper) Every combination keeps the same options from the start's frontier as from the start. -/
theorem keep_buildAll (S : Finset κ) (Ls : List (Finset (κ → κ))) (hLs : ∀ L ∈ Ls, ∀ f ∈ L, Monotone f) :
    keep (buildAll S Ls) = keep (buildAll (keep S) Ls) := by
  sorry

/-- **A block built one safeguard at a time.** When every level of every safeguard is a monotone map on keys, the
options kept after each safeguard, in turn, are exactly the options of all the combinations that no other beats.
`Unit` of `examples/advise.py` builds a jointly set term's block this way when the term is a monotone fold. -/
theorem one_at_a_time (Ls : List (Finset (κ → κ))) (hLs : ∀ L ∈ Ls, ∀ f ∈ L, Monotone f) (S : Finset κ) :
    buildKeep S Ls = keep (buildAll S Ls) := by
  sorry

end Build

section Hard

/-!
### How hard the advice is

The reductions behind the hardness of the advice. Each safeguard is on or off at unit cost; on, it sets its terms to
`0`, and off, it leaves them at `1`. A route over two vertices' terms multiplies them (vertex cover) or takes their
either-of (densest subgraph); a route over one term reads it alone (set cover). Every number is `0` or `1`.
-/

variable {V : Type*} [DecidableEq V]

/-- A vertex's term: `0` when its safeguard is on (in `S`), `1` when it is off. -/
noncomputable def offTerm (S : Finset V) (v : V) : ℝ := if v ∈ S then 0 else 1

/-- (helper) A vertex's term is `0` or `1`, so at least `0`. -/
theorem offTerm_nonneg (S : Finset V) (v : V) : 0 ≤ offTerm S v := by
  sorry

/-- **Vertex cover.** With a route `x a · x b` for each edge `(a, b)`, the bound of the safeguards `S` is `0` exactly
when `S` covers every edge. -/
theorem cover_bound_zero_iff (E : Finset (V × V)) (S : Finset V) :
    ∑ e ∈ E, offTerm S e.1 * offTerm S e.2 = 0 ↔ ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S := by
  sorry

/-- **The least is `0` exactly when a cover fits the budget.** At unit costs a configuration's cost is the number of
safeguards on, so some configuration within the budget `k` has bound `0` exactly when the graph has a vertex cover of
at most `k` vertices. Vertex cover is NP-complete (Garey, Johnson, and Stockmeyer 1976;
not stated or checked here), so deciding it is NP-hard, with every number `0` or `1`. -/
theorem least_zero_iff_cover (E : Finset (V × V)) (k : ℕ) :
    (∃ S : Finset V, S.card ≤ k ∧ ∑ e ∈ E, offTerm S e.1 * offTerm S e.2 = 0) ↔
      ∃ S : Finset V, S.card ≤ k ∧ ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S := by
  sorry

/-- **No finite ratio.** A value not below a least value of `0`, and within any factor `c` of it, is `0`. So an
algorithm that came within a finite factor of the least would decide whether the least is `0`. -/
theorem no_ratio {a least c : ℝ} (h0 : least = 0) (hlo : least ≤ a) (hc : a ≤ c * least) : a = 0 := by
  sorry

/-- **Densest subgraph.** With a route `x a ⊕ x b = x a + x b − x a · x b` for each edge, the bound of the safeguards
`S` is the number of edges less the number with both ends in `S`; so the bound that `k` safeguards remove is the
number of edges of the subgraph they induce. -/
theorem oplus_removed (E : Finset (V × V)) (S : Finset V) :
    ∑ e ∈ E, (offTerm S e.1 + offTerm S e.2 - offTerm S e.1 * offTerm S e.2)
      = (E.card : ℝ) - ((E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).card : ℝ) := by
  sorry

variable {σ τ : Type*} [DecidableEq τ]

/-- A term under safeguards that each set several terms: `0` when one of the safeguards on (`S`) sets it, `1`
otherwise. -/
noncomputable def coverTerm (M : σ → Finset τ) (S : Finset σ) (t : τ) : ℝ := if t ∈ S.biUnion M then 0 else 1

/-- **Set cover.** With a route for each term that reads it alone, and safeguards that set several terms, the bound
of `S` is `0` exactly when the terms `S` sets cover every term. So among the configurations of least bound, the
least-cost one (the tie-break) is a least-weight set cover. -/
theorem setcover_bound_zero_iff (M : σ → Finset τ) (T : Finset τ) (S : Finset σ) :
    ∑ t ∈ T, coverTerm M S t = 0 ↔ T ⊆ S.biUnion M := by
  sorry

/-- **The dynamic program's step.** Two parts of a route read disjoint safeguards, whose costs add, and the route
combines their values by `φ`, nondecreasing in each. Then the route reaches a value `v` within the budget `b` exactly
when the budget splits as `b₁ + b₂ ≤ b` and the parts reach values `u₁` and `u₂` within `b₁` and `b₂` with
`φ u₁ u₂ ≤ v`. So each node of a read-once route needs only its children's tables of what they reach within each
budget, and an aggregate over routes on disjoint terms needs only the routes' tables. -/
theorem read_once_split {C₁ C₂ : Type*} (cost₁ : C₁ → ℝ) (cost₂ : C₂ → ℝ) (f₁ : C₁ → ℝ) (f₂ : C₂ → ℝ)
    (φ : ℝ → ℝ → ℝ) (hφ : ∀ a a' c c', a ≤ a' → c ≤ c' → φ a c ≤ φ a' c') (b v : ℝ) :
    (∃ c₁ c₂, cost₁ c₁ + cost₂ c₂ ≤ b ∧ φ (f₁ c₁) (f₂ c₂) ≤ v) ↔
      ∃ b₁ b₂ u₁ u₂, b₁ + b₂ ≤ b ∧ φ u₁ u₂ ≤ v ∧ (∃ c₁, cost₁ c₁ ≤ b₁ ∧ f₁ c₁ ≤ u₁) ∧
        (∃ c₂, cost₂ c₂ ≤ b₂ ∧ f₂ c₂ ≤ u₂) := by
  sorry

end Hard

end Veil.AdviseScale
