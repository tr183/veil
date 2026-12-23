/-
veil: release 52, the advice at the catalog's scale (Propositions 10.32 and 10.34). PROOFS, 9 December 2026.
The statements are those of statements/AdviseScale_Statements.lean, word for word. Helper lemmas carry docstrings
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
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have ha' : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha i (mem_insert_of_mem hi)
    have hab' : ∀ i ∈ s, a i ≤ b i := fun i hi => hab i (mem_insert_of_mem hi)
    have hbU' : ∀ i ∈ s, b i ≤ U i := fun i hi => hbU i (mem_insert_of_mem hi)
    have haj := ha j (mem_insert_self j s)
    have habj := hab j (mem_insert_self j s)
    have hbUj := hbU j (mem_insert_self j s)
    have ih' := ih ha' hab' hbU'
    have hPa : ∏ i ∈ s, a i ≤ ∏ i ∈ s, b i := prod_le_prod₀ ha' hab'
    have hPb : ∏ i ∈ s, b i ≤ ∏ i ∈ s, U i :=
      prod_le_prod₀ (fun i hi => le_trans (ha' i hi) (hab' i hi)) hbU'
    have hsum : ∑ i ∈ s, (b i - a i) * ∏ k ∈ (insert j s).erase i, U k
        = U j * ∑ i ∈ s, (b i - a i) * ∏ k ∈ s.erase i, U k := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hij : j ≠ i := fun h => hj (by rw [h]; exact hi)
      rw [erase_insert_of_ne hij, prod_insert (fun h => hj (mem_of_mem_erase h))]
      ring
    rw [prod_insert hj, prod_insert hj, sum_insert hj, erase_insert hj, hsum]
    have h1 : (b j - a j) * ∏ i ∈ s, b i ≤ (b j - a j) * ∏ i ∈ s, U i :=
      mul_le_mul_of_nonneg_left hPb (sub_nonneg.2 habj)
    have h2 : a j * (∏ i ∈ s, b i - ∏ i ∈ s, a i) ≤ U j * (∏ i ∈ s, b i - ∏ i ∈ s, a i) :=
      mul_le_mul_of_nonneg_right (le_trans habj hbUj) (sub_nonneg.2 hPa)
    have h3 : U j * (∏ i ∈ s, b i - ∏ i ∈ s, a i) ≤ U j * ∑ i ∈ s, (b i - a i) * ∏ k ∈ s.erase i, U k :=
      mul_le_mul_of_nonneg_left ih' (le_trans haj (le_trans habj hbUj))
    nlinarith [h1, h2, h3]

/-- (helper) The either-of factor of chances is a chance. -/
theorem eitherOf_mem (B : Finset ι) (x : ι → ℝ) (h0 : ∀ j ∈ B, 0 ≤ x j) (h1 : ∀ j ∈ B, x j ≤ 1) :
    0 ≤ eitherOf B x ∧ eitherOf B x ≤ 1 := by
  unfold eitherOf
  split_ifs
  · have hp0 : 0 ≤ ∏ j ∈ B, (1 - x j) := prod_nonneg fun j hj => sub_nonneg.2 (h1 j hj)
    have hp1 : ∏ j ∈ B, (1 - x j) ≤ 1 :=
      prod_le_one₀ (fun j hj => sub_nonneg.2 (h1 j hj)) (fun j hj => by linarith [h0 j hj])
    constructor <;> linarith
  · norm_num

/-- (helper) The either-of factor is monotone in each term, on chances. -/
theorem eitherOf_mono (B : Finset ι) (x y : ι → ℝ) (hxy : ∀ j ∈ B, x j ≤ y j) (hy1 : ∀ j ∈ B, y j ≤ 1) :
    eitherOf B x ≤ eitherOf B y := by
  unfold eitherOf
  split_ifs
  · have h : ∏ j ∈ B, (1 - y j) ≤ ∏ j ∈ B, (1 - x j) :=
      prod_le_prod₀ (fun j hj => sub_nonneg.2 (hy1 j hj)) (fun j hj => by linarith [hxy j hj])
    linarith
  · exact le_refl _

/-- (helper) The either-of factor rises from `m` to `g` by at most the sum, over its terms, of each one's rise times
`∏ (1 − lo k)` over the others, when `lo ≤ m ≤ g ≤ 1`. -/
theorem eitherOf_sub_le (B : Finset ι) (m g lo : ι → ℝ) (hlm : ∀ j ∈ B, lo j ≤ m j) (hmg : ∀ j ∈ B, m j ≤ g j)
    (hg1 : ∀ j ∈ B, g j ≤ 1) :
    eitherOf B g - eitherOf B m ≤ ∑ j ∈ B, (g j - m j) * ∏ k ∈ B.erase j, (1 - lo k) := by
  unfold eitherOf
  split_ifs with hB
  · calc 1 - ∏ j ∈ B, (1 - g j) - (1 - ∏ j ∈ B, (1 - m j))
        = ∏ j ∈ B, (1 - m j) - ∏ j ∈ B, (1 - g j) := by ring
      _ ≤ ∑ j ∈ B, ((1 - m j) - (1 - g j)) * ∏ k ∈ B.erase j, (1 - lo k) :=
          prod_sub_le B (fun j => 1 - g j) (fun j => 1 - m j) (fun j => 1 - lo j)
            (fun j hj => sub_nonneg.2 (hg1 j hj)) (fun j hj => by linarith [hmg j hj])
            (fun j hj => by linarith [hlm j hj])
      _ = ∑ j ∈ B, (g j - m j) * ∏ k ∈ B.erase j, (1 - lo k) := sum_congr rfl fun j _ => by ring
  · rw [Finset.not_nonempty_iff_eq_empty.1 hB]
    simp

/-- **A route of chances is monotone**: with a weight at least `0`, raising terms within `[0, 1]` never lowers it. -/
theorem prodRoute_mono (w : ℝ) (hw : 0 ≤ w) (A B : Finset ι) (x y : ι → ℝ) (h0 : ∀ i, 0 ≤ x i)
    (hxy : ∀ i, x i ≤ y i) (hy1 : ∀ i, y i ≤ 1) :
    prodRoute w A B x ≤ prodRoute w A B y := by
  unfold prodRoute
  have hPA : ∏ i ∈ A, x i ≤ ∏ i ∈ A, y i := prod_le_prod₀ (fun i _ => h0 i) (fun i _ => hxy i)
  have hPA0 : 0 ≤ ∏ i ∈ A, y i := prod_nonneg fun i _ => le_trans (h0 i) (hxy i)
  have hE := eitherOf_mono B x y (fun j _ => hxy j) (fun j _ => hy1 j)
  have hE0 := (eitherOf_mem B x (fun j _ => h0 j) (fun j _ => le_trans (hxy j) (hy1 j))).1
  have hwP : w * ∏ i ∈ A, x i ≤ w * ∏ i ∈ A, y i := mul_le_mul_of_nonneg_left hPA hw
  exact mul_le_mul hwP hE hE0 (mul_nonneg hw hPA0)

/-- **The gain cut is valid.** For a route of chances with a weight at least `0`, and any two points `g` and `v` of
the box `[lo, 1]` (with `lo ≥ 0`): the route at `v` is at least its value at `g`, less, for each term below `g`, the
drop times the route's largest slope in that term over the box below `g` (`slopeA` for a term of `A`, `slopeB` for
a term of `B`). The cut is tight at `v = g`. This is the row `advise_oa` adds at each configuration it proposes. -/
theorem gain_cut (w : ℝ) (hw : 0 ≤ w) (A B : Finset ι) (lo g v : ι → ℝ) (hlo : ∀ i, 0 ≤ lo i)
    (hlv : ∀ i, lo i ≤ v i) (hv1 : ∀ i, v i ≤ 1) (hlg : ∀ i, lo i ≤ g i) (hg1 : ∀ i, g i ≤ 1) :
    prodRoute w A B g - ∑ i ∈ A, slopeA w A B g i * max (g i - v i) 0
      - ∑ j ∈ B, slopeB w A B g lo j * max (g j - v j) 0 ≤ prodRoute w A B v := by
  obtain ⟨m, hm⟩ : ∃ m : ι → ℝ, ∀ i, m i = min (v i) (g i) := ⟨fun i => min (v i) (g i), fun _ => rfl⟩
  have hm0 : ∀ i, 0 ≤ m i := fun i => by
    rw [hm i]
    exact le_min (le_trans (hlo i) (hlv i)) (le_trans (hlo i) (hlg i))
  have hlm : ∀ i, lo i ≤ m i := fun i => by
    rw [hm i]
    exact le_min (hlv i) (hlg i)
  have hmv : ∀ i, m i ≤ v i := fun i => by
    rw [hm i]
    exact min_le_left _ _
  have hmg : ∀ i, m i ≤ g i := fun i => by
    rw [hm i]
    exact min_le_right _ _
  have hgm : ∀ i, max (g i - v i) 0 = g i - m i := by
    intro i
    rw [hm i]
    rcases le_total (v i) (g i) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]
      ring
  have h1 : prodRoute w A B m ≤ prodRoute w A B v := prodRoute_mono w hw A B m v hm0 hmv hv1
  have hPA : ∏ i ∈ A, g i - ∏ i ∈ A, m i ≤ ∑ i ∈ A, (g i - m i) * ∏ k ∈ A.erase i, g k :=
    prod_sub_le A m g g (fun i _ => hm0 i) (fun i _ => hmg i) (fun i _ => le_refl _)
  have hE := eitherOf_sub_le B m g lo (fun j _ => hlm j) (fun j _ => hmg j) (fun j _ => hg1 j)
  have hEg := eitherOf_mem B g (fun j _ => le_trans (hlo j) (hlg j)) (fun j _ => hg1 j)
  have hEm := eitherOf_mono B m g (fun j _ => hmg j) (fun j _ => hg1 j)
  have hPm : ∏ i ∈ A, m i ≤ ∏ i ∈ A, g i := prod_le_prod₀ (fun i _ => hm0 i) (fun i _ => hmg i)
  have hPm0 : 0 ≤ ∏ i ∈ A, m i := prod_nonneg fun i _ => hm0 i
  have hPg0 : 0 ≤ ∏ i ∈ A, g i := le_trans hPm0 hPm
  have key : prodRoute w A B g - prodRoute w A B m ≤
      w * (eitherOf B g * ∑ i ∈ A, (g i - m i) * ∏ k ∈ A.erase i, g k)
      + w * ((∏ i ∈ A, g i) * ∑ j ∈ B, (g j - m j) * ∏ k ∈ B.erase j, (1 - lo k)) := by
    unfold prodRoute
    have e1 : (∏ i ∈ A, g i - ∏ i ∈ A, m i) * eitherOf B g
        ≤ eitherOf B g * ∑ i ∈ A, (g i - m i) * ∏ k ∈ A.erase i, g k := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hPA hEg.1
    have e2 : (∏ i ∈ A, m i) * (eitherOf B g - eitherOf B m)
        ≤ (∏ i ∈ A, g i) * ∑ j ∈ B, (g j - m j) * ∏ k ∈ B.erase j, (1 - lo k) :=
      mul_le_mul hPm hE (sub_nonneg.2 hEm) hPg0
    have e3 := mul_le_mul_of_nonneg_left (add_le_add e1 e2) hw
    nlinarith [e3]
  have sA : ∑ i ∈ A, slopeA w A B g i * max (g i - v i) 0
      = w * (eitherOf B g * ∑ i ∈ A, (g i - m i) * ∏ k ∈ A.erase i, g k) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [hgm i]
    unfold slopeA
    ring
  have sB : ∑ j ∈ B, slopeB w A B g lo j * max (g j - v j) 0
      = w * ((∏ i ∈ A, g i) * ∑ j ∈ B, (g j - m j) * ∏ k ∈ B.erase j, (1 - lo k)) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hgm j]
    unfold slopeB
    ring
  rw [sA, sB]
  linarith [key, h1]

/-- (helper) The steps of a staircase down to its `K`-th value, from `g ≤ a 0`, add up to `max (g − a K) 0`. -/
theorem staircase_aux (a : ℕ → ℝ) (ha : Antitone a) (g : ℝ) (hg : g ≤ a 0) (K : ℕ) :
    ∑ k ∈ range K, (if a (k + 1) < g then min (a k) g - a (k + 1) else 0) = max (g - a K) 0 := by
  induction K with
  | zero => rw [Finset.sum_range_zero, max_eq_right (by linarith)]
  | succ K ih =>
    rw [sum_range_succ, ih]
    have hK : a (K + 1) ≤ a K := ha (Nat.le_succ K)
    by_cases h1 : a (K + 1) < g
    · rw [ite_eq_left h1]
      by_cases h2 : g ≤ a K
      · rw [min_eq_right h2, max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · push Not at h2
        rw [min_eq_left h2.le, max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
    · rw [ite_eq_right h1]
      push Not at h1
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      ring

/-- **The staircase.** A term's values form a staircase `a 0 > a 1 > ⋯ > a n`, and `y[k] = 1` when the term is at
most `a (k + 1)`. A configuration at the `K`-th value takes exactly the steps down to it, so the cut's steps below a
point `g ≤ a 0`, each `min (a k) g − a (k + 1)` where `a (k + 1) < g`, add up to the drop `max (g − a K) 0`. -/
theorem staircase (a : ℕ → ℝ) (ha : StrictAnti a) {n K : ℕ} (hK : K ≤ n) {g : ℝ} (hg : g ≤ a 0) :
    ∑ k ∈ range n, (if a (k + 1) < g then min (a k) g - a (k + 1) else 0) * (if a K ≤ a (k + 1) then 1 else 0)
      = max (g - a K) 0 := by
  have hsum : ∀ k ∈ range n, (if a (k + 1) < g then min (a k) g - a (k + 1) else 0)
      * (if a K ≤ a (k + 1) then 1 else 0)
      = if k < K then (if a (k + 1) < g then min (a k) g - a (k + 1) else 0) else 0 := by
    intro k _
    by_cases hk : k < K
    · have h : a K ≤ a (k + 1) := ha.antitone (by omega)
      rw [ite_eq_left h, ite_eq_left hk, mul_one]
    · have h : ¬ a K ≤ a (k + 1) := by
        rw [ha.le_iff_ge]
        omega
      rw [ite_eq_right h, ite_eq_right hk, mul_zero]
  rw [sum_congr rfl hsum, ← sum_filter]
  have hf : (range n).filter (fun k => k < K) = range K := by
    ext k
    simp only [mem_filter, mem_range]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨by omega, h⟩
  rw [hf, staircase_aux a ha.antitone g hg K]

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
  have hst : ∀ t, ∑ k ∈ range (n t), cutCoef w A B g lo a t k * (if a t (K t) ≤ a t (k + 1) then 1 else 0)
      = slope w A B g lo t * max (g t - a t (K t)) 0 := by
    intro t
    simp only [cutCoef, mul_assoc]
    rw [← mul_sum, staircase (a t) (ha t) (hK t) (hg t)]
  simp only [hst, slope, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  have hv : ∀ t, a t (K t) ≤ a t 0 := fun t => (ha t).antitone (Nat.zero_le _)
  have := gain_cut w hw A B lo g (fun t => a t (K t)) hlo0 (fun t => le_trans (hlo t) ((ha t).antitone (hK t)))
    (fun t => le_trans (hv t) (htop t)) hlg (fun t => le_trans (hg t) (htop t))
  linarith

/-- **The staircase indicators fall along the staircase**: a configuration at or below `a (k + 2)` is at or below
`a (k + 1)`, so the rows `y[t, k + 1] ≤ y[t, k]` of `advise_oa` hold at every configuration's indicators. -/
theorem staircase_ind_antitone (a : ℕ → ℝ) (ha : StrictAnti a) (K k : ℕ) :
    (if a K ≤ a (k + 2) then (1 : ℝ) else 0) ≤ if a K ≤ a (k + 1) then 1 else 0 := by
  have h : a (k + 2) ≤ a (k + 1) := ha.antitone (by omega)
  by_cases h1 : a K ≤ a (k + 2)
  · rw [ite_eq_left h1, ite_eq_left (le_trans h1 h)]
  · rw [ite_eq_right h1]
    split_ifs <;> norm_num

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
  exact hL σ (fun t k => if a t (K σ t) ≤ a t (k + 1) then 1 else 0)
    (fun r => prodRoute (w r) (A r) (B r) (fun t => a t (K σ t))) hσ (hRows σ hσ) (fun _ _ => le_refl _)
    fun r g hg => cut_valid (w r) (hw r) (A r) (B r) a ha n (K σ) (hK σ) lo g hlo0 hlo htop
      (fun t => (hG g hg t).1) (fun t => (hG g hg t).2)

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
  have := master_le a ha n lo hlo0 hlo htop w hw A B Gs hG K hK Budget Φ L Rows hRows hL σ hσ
  linarith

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
  unfold keep
  exact mem_filter

/-- (helper) The options kept are options. -/
theorem keep_subset (S : Finset κ) : keep S ⊆ S := by
  intro x hx
  exact ((mem_keep S x).1 hx).1

/-- (helper) Every option is beaten or matched by one kept. -/
theorem keep_covers (S : Finset κ) : ∀ x ∈ S, ∃ y ∈ keep S, y ≤ x := by
  intro x hx
  obtain ⟨y, hyx, hy⟩ := exists_minimal_le_of_wellFoundedLT (fun _ : S => True) ⟨x, hx⟩ trivial
  refine ⟨y.1, ?_, hyx⟩
  rw [mem_keep]
  refine ⟨y.2, fun z hz hzy => ?_⟩
  exact hy.2 trivial (show (⟨z, hz⟩ : S) ≤ y from hzy)

/-- (helper) Growing keeps inclusion. -/
theorem grow_subset {S T : Finset κ} (L : Finset (κ → κ)) (h : S ⊆ T) : grow S L ⊆ grow T L := by
  intro x hx
  simp only [grow, mem_biUnion, mem_image] at hx ⊢
  obtain ⟨s, hs, f, hf, rfl⟩ := hx
  exact ⟨s, h hs, f, hf, rfl⟩

/-- (helper) With monotone levels, growing keeps covering: if every option of `T` is beaten or matched by one of `S`,
the same holds after the next safeguard. -/
theorem grow_covers {S T : Finset κ} (L : Finset (κ → κ)) (hL : ∀ f ∈ L, Monotone f)
    (h : ∀ x ∈ T, ∃ y ∈ S, y ≤ x) : ∀ x ∈ grow T L, ∃ y ∈ grow S L, y ≤ x := by
  intro x hx
  simp only [grow, mem_biUnion, mem_image] at hx
  obtain ⟨t, ht, f, hf, rfl⟩ := hx
  obtain ⟨s, hs, hst⟩ := h t ht
  refine ⟨f s, ?_, hL f hf hst⟩
  simp only [grow, mem_biUnion, mem_image]
  exact ⟨s, hs, f, hf, rfl⟩

/-- (helper) A part that covers the whole keeps the same options. -/
theorem keep_eq_of_covers {S T : Finset κ} (hST : S ⊆ T) (h : ∀ x ∈ T, ∃ y ∈ S, y ≤ x) : keep T = keep S := by
  ext x
  rw [mem_keep, mem_keep]
  constructor
  · rintro ⟨hxT, hx⟩
    obtain ⟨y, hyS, hyx⟩ := h x hxT
    have hxy := hx y (hST hyS) hyx
    have hxy' : x = y := le_antisymm hxy hyx
    subst hxy'
    exact ⟨hyS, fun z hz hzx => hx z (hST hz) hzx⟩
  · rintro ⟨hxS, hx⟩
    refine ⟨hST hxS, fun z hz hzx => ?_⟩
    obtain ⟨y, hyS, hyz⟩ := h z hz
    exact le_trans (hx y hyS (le_trans hyz hzx)) hyz

/-- **A block extended by one safeguard.** When each level of the safeguard is a monotone map on keys, the options no
other beats among the frontier so far, grown by the safeguard, are those no other beats among all the options so
far, grown by it: an option beaten before is beaten, under every level, by the one that beat it. -/
theorem front_extend (S : Finset κ) (L : Finset (κ → κ)) (hL : ∀ f ∈ L, Monotone f) :
    keep (grow S L) = keep (grow (keep S) L) := by
  exact keep_eq_of_covers (grow_subset L (keep_subset S)) (grow_covers L hL (keep_covers S))

/-- (helper) Every combination, from a part that covers the start, covers every combination from the start. -/
theorem buildAll_covers (Ls : List (Finset (κ → κ))) (hLs : ∀ L ∈ Ls, ∀ f ∈ L, Monotone f) :
    ∀ {S T : Finset κ}, S ⊆ T → (∀ x ∈ T, ∃ y ∈ S, y ≤ x) →
      buildAll S Ls ⊆ buildAll T Ls ∧ ∀ x ∈ buildAll T Ls, ∃ y ∈ buildAll S Ls, y ≤ x := by
  induction Ls with
  | nil =>
    intro S T h1 h2
    exact ⟨h1, h2⟩
  | cons L Ls ih =>
    intro S T h1 h2
    have hL := hLs L (by simp)
    exact ih (fun L' h' => hLs L' (by simp [h'])) (grow_subset L h1) (grow_covers L hL h2)

/-- (helper) Every combination keeps the same options from the start's frontier as from the start. -/
theorem keep_buildAll (S : Finset κ) (Ls : List (Finset (κ → κ))) (hLs : ∀ L ∈ Ls, ∀ f ∈ L, Monotone f) :
    keep (buildAll S Ls) = keep (buildAll (keep S) Ls) := by
  obtain ⟨h1, h2⟩ := buildAll_covers Ls hLs (keep_subset S) (keep_covers S)
  exact keep_eq_of_covers h1 h2

/-- **A block built one safeguard at a time.** When every level of every safeguard is a monotone map on keys, the
options kept after each safeguard, in turn, are exactly the options of all the combinations that no other beats.
`Unit` of `examples/advise.py` builds a jointly set term's block this way when the term is a monotone fold. -/
theorem one_at_a_time (Ls : List (Finset (κ → κ))) (hLs : ∀ L ∈ Ls, ∀ f ∈ L, Monotone f) (S : Finset κ) :
    buildKeep S Ls = keep (buildAll S Ls) := by
  induction Ls generalizing S with
  | nil => rfl
  | cons L Ls ih =>
    have ih' := ih (fun L' h' => hLs L' (by simp [h']))
    show buildKeep (grow (keep S) L) Ls = keep (buildAll (grow S L) Ls)
    rw [ih' (grow (keep S) L)]
    exact (keep_buildAll S (L :: Ls) hLs).symm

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
  unfold offTerm; split_ifs <;> norm_num

/-- **Vertex cover.** With a route `x a · x b` for each edge `(a, b)`, the bound of the safeguards `S` is `0` exactly
when `S` covers every edge. -/
theorem cover_bound_zero_iff (E : Finset (V × V)) (S : Finset V) :
    ∑ e ∈ E, offTerm S e.1 * offTerm S e.2 = 0 ↔ ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun e _ => mul_nonneg (offTerm_nonneg S e.1) (offTerm_nonneg S e.2))]
  constructor
  · intro h e he
    have h0 := h e he
    by_contra hc
    push Not at hc
    unfold offTerm at h0
    rw [ite_eq_right hc.1, ite_eq_right hc.2] at h0
    norm_num at h0
  · intro h e he
    unfold offTerm
    rcases h e he with h1 | h2
    · rw [ite_eq_left h1, zero_mul]
    · rw [ite_eq_left h2, mul_zero]

/-- **The least is `0` exactly when a cover fits the budget.** At unit costs a configuration's cost is the number of
safeguards on, so some configuration within the budget `k` has bound `0` exactly when the graph has a vertex cover of
at most `k` vertices. Vertex cover is NP-complete (Garey, Johnson, and Stockmeyer 1976;
not stated or checked here), so deciding it is NP-hard, with every number `0` or `1`. -/
theorem least_zero_iff_cover (E : Finset (V × V)) (k : ℕ) :
    (∃ S : Finset V, S.card ≤ k ∧ ∑ e ∈ E, offTerm S e.1 * offTerm S e.2 = 0) ↔
      ∃ S : Finset V, S.card ≤ k ∧ ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S := by
  constructor
  · rintro ⟨S, hk, h⟩
    exact ⟨S, hk, (cover_bound_zero_iff E S).1 h⟩
  · rintro ⟨S, hk, h⟩
    exact ⟨S, hk, (cover_bound_zero_iff E S).2 h⟩

/-- **No finite ratio.** A value not below a least value of `0`, and within any factor `c` of it, is `0`. So an
algorithm that came within a finite factor of the least would decide whether the least is `0`. -/
theorem no_ratio {a least c : ℝ} (h0 : least = 0) (hlo : least ≤ a) (hc : a ≤ c * least) : a = 0 := by
  rw [h0, mul_zero] at hc
  rw [h0] at hlo
  linarith

/-- **Densest subgraph.** With a route `x a ⊕ x b = x a + x b − x a · x b` for each edge, the bound of the safeguards
`S` is the number of edges less the number with both ends in `S`; so the bound that `k` safeguards remove is the
number of edges of the subgraph they induce. -/
theorem oplus_removed (E : Finset (V × V)) (S : Finset V) :
    ∑ e ∈ E, (offTerm S e.1 + offTerm S e.2 - offTerm S e.1 * offTerm S e.2)
      = (E.card : ℝ) - ((E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).card : ℝ) := by
  have h : ∀ e ∈ E, offTerm S e.1 + offTerm S e.2 - offTerm S e.1 * offTerm S e.2
      = 1 - (if e.1 ∈ S ∧ e.2 ∈ S then (1 : ℝ) else 0) := by
    intro e _
    unfold offTerm
    by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp [h1, h2]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_boole]
  simp

variable {σ τ : Type*} [DecidableEq τ]

/-- A term under safeguards that each set several terms: `0` when one of the safeguards on (`S`) sets it, `1`
otherwise. -/
noncomputable def coverTerm (M : σ → Finset τ) (S : Finset σ) (t : τ) : ℝ := if t ∈ S.biUnion M then 0 else 1

/-- **Set cover.** With a route for each term that reads it alone, and safeguards that set several terms, the bound
of `S` is `0` exactly when the terms `S` sets cover every term. So among the configurations of least bound, the
least-cost one (the tie-break) is a least-weight set cover. -/
theorem setcover_bound_zero_iff (M : σ → Finset τ) (T : Finset τ) (S : Finset σ) :
    ∑ t ∈ T, coverTerm M S t = 0 ↔ T ⊆ S.biUnion M := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun t _ => by unfold coverTerm; split_ifs <;> norm_num)]
  constructor
  · intro h t ht
    have h0 := h t ht
    by_contra hc
    unfold coverTerm at h0
    rw [ite_eq_right hc] at h0
    norm_num at h0
  · intro h t ht
    unfold coverTerm
    rw [ite_eq_left (h ht)]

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
  constructor
  · rintro ⟨c₁, c₂, hb, hv⟩
    exact ⟨cost₁ c₁, cost₂ c₂, f₁ c₁, f₂ c₂, hb, hv, ⟨c₁, le_rfl, le_rfl⟩, ⟨c₂, le_rfl, le_rfl⟩⟩
  · rintro ⟨b₁, b₂, u₁, u₂, hb, hv, ⟨c₁, hc₁, hu₁⟩, ⟨c₂, hc₂, hu₂⟩⟩
    exact ⟨c₁, c₂, by linarith, le_trans (hφ _ _ _ _ hu₁ hu₂) hv⟩

end Hard

end Veil.AdviseScale
