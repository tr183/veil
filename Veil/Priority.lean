/-
veil: release 57, severe harm first, derived from the veil (Section 10, "What bounds the choice of a tolerance"; used in
Sections 1.1 and 15). PROOFS, 23 December 2026.
The statements are those of statements/Priority_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Horizon
import Veil.Tolerance

/-!
# Veil.Priority: a harm that ends the world comes first

The chooser behind the veil may live in any generation, counts them all alike, and compares two plans by what the first
`N` generations are worth, for every large `N`. Letters: `S g`, the chance that nothing else has ended the world by the
end of generation `g`; `q g`, the chance, given that, that no world-ending harm has come by then under the plan, tending
to `1 − P`; `w g`, what a generation's life is worth if it lives, not living being `0`. Generations are counted from
`0`. `total S q w N` is the worth of the first `N` generations (`Veil.Tolerance.expected_worth`).

1. `severe_harm_first`: if the sum of the `S g` is infinite, `P x < P y`, a life under `x` is worth at least `v > 0`,
   and what `y` gives beyond `x` has a finite sum, the lead of `x` over `y` grows without bound. `passing_gain_loses`:
   so it is where `y` gives more in only finitely many generations. `every_valuation`: so it is for every increasing
   valuation of a generation's life, whatever its attitude to risk. `expected_priority`: the same for events on a
   probability space. No bound on `w y` is used, nor that the `q g` fall. `lasting_loss_loses`: a harm that the world
   survives comes first too, if it leaves every later generation worse off by at least a fixed amount.
2. Work that is repeated, with a charge `p g` in generation `g` (`lasts`, `lasts_is_chance`): `postponing_better`,
   refusing it for the first `M` generations is better than doing it at once, if the expected number of generations
   under the work itself is infinite; `postponing_better_lasting`, as where the work's chance is below one.
3. Refusing forever. `total_chance_falls`: if the charges have a finite sum, waiting makes the chance of a harm as small
   as one likes. `forever_beaten`: with a lasting gain `b`, a plan that waits and then works is worth at least as much
   as refusing forever, for every `N`, if its chance is at most `b / (v + b)`; below that the lead grows without bound.
   `waiting_longer`, `no_best_plan`: each further wait that saves a charge is better, so if the charges never stop, no
   plan of the family is best, refusing forever included. `forever_best`: if the charges have no finite sum, refusing
   forever is best of the family.
4. A world that ends anyway: `one_gain_price`, the exact price of a gain to one generation; `worked_price`.
5. The worst-off generation: `worst_off_first`, for a chooser who looks only at the lowest prospect.

`Veil.PriorityControls` shows what each premise is for.
-/

open MeasureTheory Filter Finset
open scoped Topology ProbabilityTheory

namespace Veil.Priority

/-! ### 1. The priority of a harm that ends the world -/

/-- (definition) The worth of the first `N` generations under a plan: generation `g` lives with chance `S g * q g`, and
its life is then worth `w g`. -/
def total (S q w : ℕ → ℝ) (N : ℕ) : ℝ := ∑ g ∈ range N, S g * q g * w g

/-- (helper) Weights with an infinite sum, times terms that stay above a positive number from some point on, sum to
infinity. -/
theorem weighted_sum_atTop (S d : ℕ → ℝ) (c : ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S) (hc : 0 < c)
    (hd : ∀ᶠ g in atTop, c ≤ d g) : Tendsto (fun N => ∑ g ∈ range N, S g * d g) atTop atTop := by
  have h1 := (not_summable_iff_tendsto_nat_atTop_of_nonneg hS).1 hsum
  obtain ⟨M, hM⟩ := eventually_atTop.1 hd
  have h2 : Tendsto (fun N => c * ∑ g ∈ range N, S g + (∑ g ∈ range M, S g * d g - c * ∑ g ∈ range M, S g))
      atTop atTop := tendsto_atTop_add_const_right _ _ (h1.const_mul_atTop hc)
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [eventually_ge_atTop M] with N hN
  rw [← sum_range_add_sum_Ico _ hN, ← sum_range_add_sum_Ico _ hN]
  have h3 : c * ∑ g ∈ Ico M N, S g ≤ ∑ g ∈ Ico M N, S g * d g := by
    rw [mul_sum]
    refine sum_le_sum fun g hg => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hM g (mem_Ico.1 hg).1) (hS g)
  linarith

/-- (helper) A lead that grows without bound is a lead from some `N` on. -/
theorem lead_eventually (A B : ℕ → ℝ) (h : Tendsto (fun N => A N - B N) atTop atTop) : ∀ᶠ N in atTop, B N < A N := by
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with N hN
  linarith

/-- **A harm that ends the world comes first.** Let the sum of the `S g` be infinite, as where a world without the risk
has a chance of lasting for good (`Veil.Tolerance.lasting_sum_infinite`). Let plan `x` bring a world-ending harm with a
smaller chance than `y`, `P x < P y`, and let what `y` gives beyond `x`, weighed by `S g`, have a finite sum. Then the
worth of the first `N` generations under `x` less that under `y` grows without bound, so `x` is worth more from some `N`
on. Premises: a generation's life under `x` is worth at least `v > 0`; the `q y g` are not negative. That the `q g` are
at most one, or fall, is not used, nor any lower bound on what a life under `y` is worth. -/
theorem severe_harm_first (v Px Py : ℝ) (S qx qy wx wy : ℕ → ℝ) (hv : 0 < v) (hS : ∀ g, 0 ≤ S g)
    (hsum : ¬ Summable S) (hqx : Tendsto qx atTop (𝓝 (1 - Px))) (hqy : Tendsto qy atTop (𝓝 (1 - Py))) (hP : Px < Py)
    (hy : ∀ g, 0 ≤ qy g) (hwx : ∀ g, v ≤ wx g) (hgain : Summable fun g => S g * max 0 (wy g - wx g)) :
    Tendsto (fun N => total S qx wx N - total S qy wy N) atTop atTop ∧
      ∀ᶠ N in atTop, total S qy wy N < total S qx wx N := by
  have key : Tendsto (fun N => total S qx wx N - total S qy wy N) atTop atTop := by
    obtain ⟨B, hB⟩ := hqy.bddAbove_range
    have hB' : ∀ g, qy g ≤ B := fun g => hB ⟨g, rfl⟩
    have hB0 : 0 ≤ B := (hy 0).trans (hB' 0)
    -- the first sum of the proof: what the higher chance of living is worth
    have h1 : Tendsto (fun N => ∑ g ∈ range N, S g * ((qx g - qy g) * wx g)) atTop atTop := by
      refine weighted_sum_atTop S _ ((Py - Px) / 2 * v) hS hsum (mul_pos (by linarith) hv) ?_
      have h2 : Tendsto (fun g => qx g - qy g) atTop (𝓝 (Py - Px)) := by
        convert hqx.sub hqy using 2
        ring
      filter_upwards [h2.eventually (eventually_ge_nhds (show (Py - Px) / 2 < Py - Px by linarith))] with g hg
      exact mul_le_mul hg (hwx g) hv.le (by linarith)
    refine tendsto_atTop_mono (fun N => ?_)
      (tendsto_atTop_add_const_right _ (-(B * ∑' g, S g * max 0 (wy g - wx g))) h1)
    -- the second sum: what `y` gives beyond `x`
    have h3 : ∑ g ∈ range N, S g * max 0 (wy g - wx g) ≤ ∑' g, S g * max 0 (wy g - wx g) :=
      hgain.sum_le_tsum _ fun g _ => mul_nonneg (hS g) (le_max_left _ _)
    have h4 : ∑ g ∈ range N, S g * ((qx g - qy g) * wx g) - (total S qx wx N - total S qy wy N) ≤
        B * ∑ g ∈ range N, S g * max 0 (wy g - wx g) := by
      rw [total, total, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun g _ => ?_
      have h5 : qy g * (wy g - wx g) ≤ B * max 0 (wy g - wx g) :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (hy g)).trans
          (mul_le_mul_of_nonneg_right (hB' g) (le_max_left _ _))
      have h6 := mul_le_mul_of_nonneg_left h5 (hS g)
      linarith
    have h7 := mul_le_mul_of_nonneg_left h3 hB0
    linarith
  exact ⟨key, lead_eventually _ _ key⟩

/-- (helper) A gain in only finitely many generations has a finite sum. -/
theorem gain_summable (S wx wy : ℕ → ℝ) (h : {g | wx g < wy g}.Finite) :
    Summable fun g => S g * max 0 (wy g - wx g) := by
  refine summable_of_hasFiniteSupport (h.subset fun g hg => ?_)
  rw [Set.mem_ofPred_eq]
  by_contra h1
  exact hg (by dsimp only; rw [max_eq_left (by linarith [not_lt.1 h1]), mul_zero])

/-- **No gain to a limited number of generations outweighs it.** The premise on the gain in `severe_harm_first` holds
where `y` gives more than `x` in only finitely many generations, however many and however much. -/
theorem passing_gain_loses (v Px Py : ℝ) (S qx qy wx wy : ℕ → ℝ) (hv : 0 < v) (hS : ∀ g, 0 ≤ S g)
    (hsum : ¬ Summable S) (hqx : Tendsto qx atTop (𝓝 (1 - Px))) (hqy : Tendsto qy atTop (𝓝 (1 - Py))) (hP : Px < Py)
    (hy : ∀ g, 0 ≤ qy g) (hwx : ∀ g, v ≤ wx g) (hgain : {g | wx g < wy g}.Finite) :
    Tendsto (fun N => total S qx wx N - total S qy wy N) atTop atTop ∧
      ∀ᶠ N in atTop, total S qy wy N < total S qx wx N := by
  exact severe_harm_first v Px Py S qx qy wx wy hv hS hsum hqx hqy hP hy hwx (gain_summable S wx wy hgain)

/-- **No attitude to risk enters.** Let a generation live at level `lx g` under `x`, at least `m`, and at `ly g` under
`y`, higher than under `x` in only finitely many generations. Then every chooser, whatever increasing valuation `u` of a
generation's life it has, ranks `x` first, if living at level `m` is worth more to it than not living (`0`). -/
theorem every_valuation (m Px Py : ℝ) (S qx qy lx ly : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S)
    (hqx : Tendsto qx atTop (𝓝 (1 - Px))) (hqy : Tendsto qy atTop (𝓝 (1 - Py))) (hP : Px < Py) (hy : ∀ g, 0 ≤ qy g)
    (hlx : ∀ g, m ≤ lx g) (hgain : {g | lx g < ly g}.Finite) (u : ℝ → ℝ) (hu : Monotone u) (hm : 0 < u m) :
    Tendsto (fun N => total S qx (fun g => u (lx g)) N - total S qy (fun g => u (ly g)) N) atTop atTop ∧
      ∀ᶠ N in atTop, total S qy (fun g => u (ly g)) N < total S qx (fun g => u (lx g)) N := by
  refine passing_gain_loses (u m) Px Py S qx qy _ _ hm hS hsum hqx hqy hP hy (fun g => hu (hlx g))
    (hgain.subset fun g hg => ?_)
  rw [Set.mem_ofPred_eq] at hg ⊢
  exact not_le.1 fun h => absurd (hu h) (not_le.2 hg)

/-- **A harm that the world survives, if its loss lasts.** Let the chance `P < 1` of an end be the same under both
plans, and let `y` bring a harm that leaves every generation from some point on worse off than under `x` by at least
`d > 0`. Then `x` comes first in the same way, whatever `y` gives to the generations before that point. A harm from
which the world recovers has a price instead (`Veil.PriorityControls.passing_harm_has_a_price`). -/
theorem lasting_loss_loses (d P : ℝ) (S q wx wy : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S)
    (hq : Tendsto q atTop (𝓝 (1 - P))) (hP : P < 1) (hd : 0 < d) (hloss : ∀ᶠ g in atTop, wy g + d ≤ wx g) :
    Tendsto (fun N => total S q wx N - total S q wy N) atTop atTop ∧
      ∀ᶠ N in atTop, total S q wy N < total S q wx N := by
  have h1 : Tendsto (fun N => total S q wx N - total S q wy N) atTop atTop := by
    have h2 : ∀ N, total S q wx N - total S q wy N = ∑ g ∈ range N, S g * (q g * (wx g - wy g)) := fun N => by
      rw [total, total, ← sum_sub_distrib]
      exact sum_congr rfl fun g _ => by ring
    simp only [h2]
    refine weighted_sum_atTop S _ ((1 - P) / 2 * d) hS hsum (mul_pos (by linarith) hd) ?_
    filter_upwards [hloss, hq.eventually (eventually_ge_nhds (show (1 - P) / 2 < 1 - P by linarith))] with g h3 h4
    exact mul_le_mul h4 (by linarith) hd.le (by linarith)
  exact ⟨h1, lead_eventually _ _ h1⟩

/-- (helper) The expected worth of the first `N` generations, with the chance of living in generation `g` split into
the chance of `E g` and the chance of `H g` given `E g`. -/
theorem expected_total {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (E H : ℕ → Set Ω)
    (hE : ∀ g, MeasurableSet (E g)) (hH : ∀ g, MeasurableSet (H g)) (w : ℕ → ℝ) (N : ℕ) :
    ∫ ω, ∑ g ∈ range N, (E g ∩ H g).indicator (fun _ => w g) ω ∂μ =
      total (fun g => μ.real (E g)) (fun g => (μ[|E g]).real (H g)) w N := by
  rw [Veil.Tolerance.expected_worth _ (fun g => (hE g).inter (hH g)) w N, total]
  refine sum_congr rfl fun g _ => ?_
  congr 1
  rw [measureReal_def, ← ProbabilityTheory.cond_mul_eq_inter (hE g), ENNReal.toReal_mul, mul_comm]
  rfl

/-- **The same for events.** On any probability space let `E g` be the event that nothing else has ended the world by
the end of generation `g`, and `Hx g` and `Hy g` the events that no world-ending harm has come by then under `x` and
under `y`. If the chances of the `E g` have an infinite sum, the chances of the `Hx g` and `Hy g` given `E g` tend to
`1 − P x` and `1 − P y` with `P x < P y`, a life under `x` is worth at least `v > 0`, and `y` gives more in only
finitely many generations, then the expected worth of the first `N` generations under `x` less that under `y` grows
without bound. -/
theorem expected_priority {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (E Hx Hy : ℕ → Set Ω) (hE : ∀ g, MeasurableSet (E g)) (hHx : ∀ g, MeasurableSet (Hx g))
    (hHy : ∀ g, MeasurableSet (Hy g)) (hsum : ¬ Summable fun g => μ.real (E g)) (v Px Py : ℝ) (wx wy : ℕ → ℝ)
    (hv : 0 < v) (hqx : Tendsto (fun g => (μ[|E g]).real (Hx g)) atTop (𝓝 (1 - Px)))
    (hqy : Tendsto (fun g => (μ[|E g]).real (Hy g)) atTop (𝓝 (1 - Py))) (hP : Px < Py) (hwx : ∀ g, v ≤ wx g)
    (hgain : {g | wx g < wy g}.Finite) :
    Tendsto (fun N => ∫ ω, ∑ g ∈ range N, (E g ∩ Hx g).indicator (fun _ => wx g) ω ∂μ -
      ∫ ω, ∑ g ∈ range N, (E g ∩ Hy g).indicator (fun _ => wy g) ω ∂μ) atTop atTop := by
  simp only [expected_total E Hx hE hHx, expected_total E Hy hE hHy]
  exact (passing_gain_loses v Px Py _ _ _ wx wy hv (fun g => measureReal_nonneg) hsum hqx hqy hP
    (fun g => measureReal_nonneg) hwx hgain).1

/-! ### 2. Work that is repeated: waiting is better -/

/-- (definition) The chance that no harm has come by the end of generation `g`, if generation `i` brings one with chance
`p i`, given that none came before. -/
def lasts (p : ℕ → ℝ) (g : ℕ) : ℝ := ∏ i ∈ range (g + 1), (1 - p i)

/-- (definition) What follows `x` in the first `M` generations and `y` from then on. With `M = ⊤` it follows `x`
forever. -/
def postponed (x y : ℕ → ℝ) (M : ℕ∞) (g : ℕ) : ℝ := if (g : ℕ∞) < M then x g else y g

/-- **What the product is.** Let `A k` be the event that the first `k` generations brought no harm, on any probability
space, and let generation `k` bring one with chance `p k`, given `A k`. Then `A (g + 1)` has chance `lasts p g`. -/
theorem lasts_is_chance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (p : ℕ → ℝ)
    (A : ℕ → Set Ω) (hA : ∀ k, MeasurableSet (A k)) (hA0 : A 0 = Set.univ) (hA' : Antitone A)
    (hp : ∀ k, μ.real (A k \ A (k + 1)) = p k * μ.real (A k)) (g : ℕ) : lasts p g = μ.real (A (g + 1)) := by
  have h1 : ∀ k, μ.real (A k) = ∏ i ∈ range k, (1 - p i) := fun k => by
    induction k with
    | zero => rw [hA0, probReal_univ, range_zero, prod_empty]
    | succ k ih =>
      have h2 := hp k
      rw [measureReal_sdiff (hA' (Nat.le_succ k)) (hA _)] at h2
      rw [prod_range_succ, ← ih]
      linarith
  rw [h1, lasts]

/-- (helper) The first `M` generations of `postponed x y M`. -/
theorem postponed_lt (x y : ℕ → ℝ) (M g : ℕ) (h : g < M) : postponed x y M g = x g := by
  exact ite_eq_left (Nat.cast_lt.2 h)

/-- (helper) `postponed x y M` from generation `M` on. -/
theorem postponed_ge (x y : ℕ → ℝ) (M g : ℕ) (h : M ≤ g) : postponed x y M g = y g := by
  exact ite_eq_right (not_lt.2 (Nat.cast_le.2 h))

/-- (helper) Every factor of `lasts` lies between `0` and `1`, so it falls. -/
theorem lasts_antitone (p : ℕ → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) : Antitone (lasts p) := by
  refine antitone_nat_of_succ_le fun g => ?_
  rw [lasts, prod_range_succ]
  exact mul_le_of_le_one_right (prod_nonneg fun i _ => sub_nonneg.2 (h1 i)) (by linarith [h0 (g + 1)])

/-- (helper) From generation `M` on, the charges of the first `M` generations are a common factor. -/
theorem lasts_split (p : ℕ → ℝ) (M g : ℕ) (h : M ≤ g) :
    lasts p g = (∏ i ∈ range M, (1 - p i)) * ∏ i ∈ Ico M (g + 1), (1 - p i) := by
  rw [lasts, prod_range_mul_prod_Ico _ (by omega)]

/-- **Work that is repeated: waiting is better.** Let a plan do the work in every generation, with charge `p i` in
generation `i`, and let another refuse it for the first `M` generations, with the charges `r i` of refusing, and then go
on in the same way, with the same charges. Let the work's charge be nowhere below that of refusing in the first `M`
generations and above it in one of them. If the expected number of generations under the work itself, the sum of the
`S g * lasts p g`, is infinite, the plan that waits is worth more, with a lead that grows without bound, whatever the
work gives in the generations that waited. `a g` is what a generation's life is worth while the work is refused, `w g`
while it is done; both are at least `v > 0` where they count. The premise on the sum is needed
(`Veil.PriorityControls.waiting_needs_lasting`): where the work ends the world for certain, and soon, waiting does not
change that. -/
theorem postponing_better (v : ℝ) (M : ℕ) (S r p a w : ℕ → ℝ) (hv : 0 < v) (hS : ∀ g, 0 ≤ S g) (hp : ∀ i, p i ≤ 1)
    (hr : ∀ i < M, r i ≤ p i) (hr' : ∃ i < M, r i < p i) (hsum : ¬ Summable fun g => S g * lasts p g)
    (ha : ∀ g < M, v ≤ a g) (hw : ∀ g, M ≤ g → v ≤ w g) :
    Tendsto (fun N => total S (lasts (postponed r p M)) (postponed a w M) N - total S (lasts p) w N) atTop atTop ∧
      ∀ᶠ N in atTop, total S (lasts p) w N < total S (lasts (postponed r p M)) (postponed a w M) N := by
  -- no charge is one, or the work would end the world for certain at that point
  have hp1 : ∀ i, p i < 1 := fun i => by
    refine lt_of_le_of_ne (hp i) fun h =>
      hsum (summable_of_hasFiniteSupport ((Set.finite_lt_nat i).subset fun g hg => ?_))
    rw [Set.mem_ofPred_eq]
    by_contra h1
    refine hg ?_
    dsimp only
    rw [lasts, prod_eq_zero (mem_range.2 (show i < g + 1 by omega)) (by rw [h, sub_self]), mul_zero]
  have hpos : ∀ g, 0 < lasts p g := fun g => prod_pos fun i _ => sub_pos.2 (hp1 i)
  have hQ : 0 < ∏ i ∈ range M, (1 - p i) := prod_pos fun i _ => sub_pos.2 (hp1 i)
  have hR : ∏ i ∈ range M, (1 - p i) < ∏ i ∈ range M, (1 - r i) := by
    obtain ⟨j, hj, hj'⟩ := hr'
    exact prod_lt_prod₀ (fun i _ => sub_pos.2 (hp1 i)) (fun i hi => by linarith [hr i (mem_range.1 hi)])
      ⟨j, mem_range.2 hj, by linarith⟩
  -- the ratio of the two chances is fixed from generation `M` on
  have h1 : ∀ g, M ≤ g → lasts (postponed r p M) g / lasts p g =
      (∏ i ∈ range M, (1 - r i)) / ∏ i ∈ range M, (1 - p i) := fun g hg => by
    have h2 : 0 < ∏ i ∈ Ico M (g + 1), (1 - p i) := prod_pos fun i _ => sub_pos.2 (hp1 i)
    rw [lasts_split _ M g hg, lasts_split p M g hg,
      prod_congr rfl fun i hi => by rw [postponed_lt r p M i (mem_range.1 hi)],
      prod_congr (s₁ := Ico M (g + 1)) rfl fun i hi => by rw [postponed_ge r p M i (mem_Ico.1 hi).1],
      mul_div_mul_right _ _ h2.ne']
  have h3 := passing_gain_loses v (1 - (∏ i ∈ range M, (1 - r i)) / ∏ i ∈ range M, (1 - p i)) 0
    (fun g => S g * lasts p g) (fun g => lasts (postponed r p M) g / lasts p g) (fun _ => 1) (postponed a w M) w hv
    (fun g => mul_nonneg (hS g) (hpos g).le) hsum
    (by
      rw [sub_sub_cancel]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop M] with g hg using (h1 g hg).symm)
    (by rw [sub_zero]; exact tendsto_const_nhds) (by linarith [(one_lt_div hQ).2 hR]) (fun _ => zero_le_one)
    (fun g => by
      rcases lt_or_ge g M with hg | hg
      · rw [postponed_lt a w M g hg]; exact ha g hg
      · rw [postponed_ge a w M g hg]; exact hw g hg)
    ((Set.finite_lt_nat M).subset fun g hg => by
      rw [Set.mem_ofPred_eq] at hg ⊢
      by_contra h
      rw [postponed_ge a w M g (not_lt.1 h)] at hg
      exact lt_irrefl _ hg)
  have h4 : ∀ N, total (fun g => S g * lasts p g) (fun g => lasts (postponed r p M) g / lasts p g) (postponed a w M) N =
      total S (lasts (postponed r p M)) (postponed a w M) N := fun N => by
    refine sum_congr rfl fun g _ => ?_
    dsimp only
    rw [mul_assoc (S g), mul_div_cancel₀ _ (hpos g).ne']
  have h5 : ∀ N, total (fun g => S g * lasts p g) (fun _ => 1) w N = total S (lasts p) w N := fun N => by
    refine sum_congr rfl fun g _ => ?_
    dsimp only
    rw [mul_one]
  simpa only [h4, h5] using h3

/-- (helper) Where the chance of lasting stays above a positive number, the expected number of generations stays
infinite. -/
theorem still_infinite (S q : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S)
    (hq : ∀ g, c ≤ q g) : ¬ Summable fun g => S g * q g := by
  intro h
  refine hsum ((h.mul_left c⁻¹).of_nonneg_of_le hS fun g => ?_)
  rw [le_inv_mul_iff₀ hc, mul_comm]
  exact mul_le_mul_of_nonneg_left (hq g) (hS g)

/-- **Waiting is better where the work's chance is below one.** `postponing_better` with its premise on the sum put as
the priority's: the sum of the `S g` is infinite, and the chance `P` that the work ever ends the world is below one. -/
theorem postponing_better_lasting (v P : ℝ) (M : ℕ) (S r p a w : ℕ → ℝ) (hv : 0 < v) (hS : ∀ g, 0 ≤ S g)
    (hsum : ¬ Summable S) (hp0 : ∀ i, 0 ≤ p i) (hp : ∀ i, p i ≤ 1) (hlim : Tendsto (lasts p) atTop (𝓝 (1 - P)))
    (hP : P < 1) (hr : ∀ i < M, r i ≤ p i) (hr' : ∃ i < M, r i < p i) (ha : ∀ g < M, v ≤ a g)
    (hw : ∀ g, M ≤ g → v ≤ w g) :
    Tendsto (fun N => total S (lasts (postponed r p M)) (postponed a w M) N - total S (lasts p) w N) atTop atTop ∧
      ∀ᶠ N in atTop, total S (lasts p) w N < total S (lasts (postponed r p M)) (postponed a w M) N := by
  exact postponing_better v M S r p a w hv hS hp hr hr' (still_infinite S _ (1 - P) (by linarith) hS hsum
    fun g => (lasts_antitone p hp0 hp).le_of_tendsto hlim g) ha hw

/-! ### 3. Refusing forever is beaten too, and no plan is best -/

/-- (definition) The worth of the first `N` generations under the plan that refuses the work for the first `M`
generations and does it from then on, with charge `p i` in generation `i` and none while it is refused. A generation is
worth `v` without the work and `v + b` with it. `M = ⊤` refuses forever (`waits_top`). The charge is what the work adds:
a hazard that refusing carries too belongs to `S g`. -/
def waits (v b : ℝ) (S p : ℕ → ℝ) (M : ℕ∞) (N : ℕ) : ℝ :=
  total S (lasts (postponed (fun _ => 0) p M)) (postponed (fun _ => v) (fun _ => v + b) M) N

/-- **`M = ⊤` refuses forever.** Its worth is `Veil.Tolerance.refused`. -/
theorem waits_top (v b : ℝ) (S p : ℕ → ℝ) (N : ℕ) : waits v b S p ⊤ N = Veil.Tolerance.refused v S N := by
  have h1 : ∀ (x y : ℕ → ℝ) (i : ℕ), postponed x y ⊤ i = x i := fun x y i => ite_eq_left (ENat.natCast_lt_top i)
  rw [waits, total, Veil.Tolerance.refused]
  refine sum_congr rfl fun g _ => ?_
  rw [h1, lasts, prod_congr rfl fun i _ => by rw [h1]]
  simp

/-- (helper) The charges of a plan that waits lie between `0` and `1`. -/
theorem charge_bounds (p : ℕ → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (M : ℕ) :
    (∀ i, 0 ≤ postponed (fun _ => 0) p M i) ∧ ∀ i, postponed (fun _ => 0) p M i ≤ 1 := by
  constructor <;> intro i <;> unfold postponed <;> split_ifs <;>
    first | exact le_rfl | exact zero_le_one | exact h0 i | exact h1 i

/-- **Waiting brings the chance as low as one likes.** If the charges have a finite sum, the plan that waits `M`
generations ends the world with a chance `P M`, at most the sum of the charges from `M` on, and `P M` falls to zero as
`M` grows. -/
theorem total_chance_falls (p : ℕ → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (hsum : Summable p) :
    ∃ P : ℕ → ℝ, (∀ M : ℕ, Tendsto (lasts (postponed (fun _ => 0) p M)) atTop (𝓝 (1 - P M))) ∧
      (∀ M, 0 ≤ P M ∧ P M ≤ ∑' i, p (i + M)) ∧ Tendsto P atTop (𝓝 0) := by
  have hq0 := fun M => (charge_bounds p h0 h1 M).1
  have hq1 := fun M => (charge_bounds p h0 h1 M).2
  have hq2 : ∀ M g : ℕ, 1 - ∑' i, p (i + M) ≤ lasts (postponed (fun _ => 0) p M) g := fun M g => by
    refine le_trans ?_ (Veil.one_sub_sum_le_prod _ (g + 1) (hq0 M) (hq1 M))
    have h2 : Summable (postponed (fun _ => 0) p M) := by
      refine (summable_nat_add_iff M).1 (((summable_nat_add_iff M).2 hsum).congr fun i => ?_)
      rw [postponed_ge _ _ M _ (Nat.le_add_left M i)]
    have h3 := h2.sum_le_tsum (range (g + 1)) fun i _ => hq0 M i
    rw [← h2.sum_add_tsum_nat_add M, sum_eq_zero fun i hi => postponed_lt _ _ M i (mem_range.1 hi), zero_add,
      tsum_congr fun i => postponed_ge (fun _ => 0) p M (i + M) (Nat.le_add_left M i)] at h3
    linarith
  have hb : ∀ M : ℕ, BddBelow (Set.range (lasts (postponed (fun _ => 0) p M))) := fun M =>
    ⟨1 - ∑' i, p (i + M), by rintro _ ⟨g, rfl⟩; exact hq2 M g⟩
  have h4 : ∀ M : ℕ, 0 ≤ 1 - ⨅ g, lasts (postponed (fun _ => 0) p M) g ∧
      1 - ⨅ g, lasts (postponed (fun _ => 0) p M) g ≤ ∑' i, p (i + M) := fun M => by
    constructor
    · have h5 : lasts (postponed (fun _ => 0) p M) 0 ≤ 1 := by
        rw [lasts, zero_add, prod_range_one]; linarith [hq0 M 0]
      linarith [ciInf_le (hb M) 0]
    · linarith [le_ciInf (hq2 M)]
  refine ⟨fun M => 1 - ⨅ g, lasts (postponed (fun _ => 0) p M) g, fun M => ?_, h4, ?_⟩
  · rw [sub_sub_cancel]
    exact tendsto_atTop_ciInf (lasts_antitone _ (hq0 M) (hq1 M)) (hb M)
  · exact squeeze_zero (fun M => (h4 M).1) (fun M => (h4 M).2) (tendsto_sum_nat_add p)

/-- **Refusing forever is beaten.** Let the work add a lasting gain `b` to every generation that has it, and let the
plan that waits `M` generations end the world with chance `P`. If `P ≤ b / (v + b)` it is worth at least as much as
refusing forever for every `N`, whatever `S` is: fact (i), `Veil.Tolerance.total_enough`, which is the case `M = 0`,
holds for the plan that waits too. If `P < b / (v + b)` and the sum of the `S g` is infinite, its lead grows without
bound. -/
theorem forever_beaten (v b P : ℝ) (hvb : 0 < v + b) (M : ℕ) (S p : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hlim : Tendsto (lasts (postponed (fun _ => 0) p M)) atTop (𝓝 (1 - P))) :
    (P ≤ b / (v + b) → ∀ N, Veil.Tolerance.refused v S N ≤ waits v b S p M N) ∧
      (P < b / (v + b) → ¬ Summable S →
        Tendsto (fun N => waits v b S p M N - Veil.Tolerance.refused v S N) atTop atTop) := by
  have hq : ∀ g, 1 - P ≤ lasts (postponed (fun _ => 0) p M) g :=
    (lasts_antitone _ (charge_bounds p h0 h1 M).1 (charge_bounds p h0 h1 M).2).le_of_tendsto hlim
  have h2 : ∀ N, waits v b S p M N - Veil.Tolerance.refused v S N = ∑ g ∈ range N,
      S g * (lasts (postponed (fun _ => 0) p M) g * postponed (fun _ => v) (fun _ => v + b) M g - v) := fun N => by
    rw [waits, total, Veil.Tolerance.refused, ← sum_sub_distrib]
    exact sum_congr rfl fun g _ => by ring
  have h3 : ∀ g, M ≤ g → (1 - P) * (v + b) - v ≤
      lasts (postponed (fun _ => 0) p M) g * postponed (fun _ => v) (fun _ => v + b) M g - v := fun g hg => by
    rw [postponed_ge (fun _ => v) _ M g hg]
    linarith [mul_le_mul_of_nonneg_right (hq g) hvb.le]
  constructor
  · intro hP N
    rw [le_div_iff₀ hvb] at hP
    rw [← sub_nonneg, h2]
    refine sum_nonneg fun g _ => mul_nonneg (hS g) ?_
    rcases lt_or_ge g M with hg | hg
    · rw [postponed_lt (fun _ => v) _ M g hg, lasts, prod_congr rfl fun i hi => by
        rw [postponed_lt (fun _ => 0) p M i (lt_of_le_of_lt (Nat.lt_succ_iff.1 (mem_range.1 hi)) hg)]]
      simp
    · linarith [h3 g hg]
  · intro hP hsum
    rw [lt_div_iff₀ hvb] at hP
    simp only [h2]
    refine weighted_sum_atTop S _ ((1 - P) * (v + b) - v) hS hsum (by linarith) ?_
    filter_upwards [eventually_ge_atTop M] with g hg using h3 g hg

/-- **Each further wait that saves a charge is better.** Of two plans that refuse for `M` and for `M' > M` generations
and then work, let the longer wait save a charge above zero. If the expected number of generations under the shorter one
is infinite, the longer is worth more, with a lead that grows without bound. This is `postponing_better` inside the
family. -/
theorem waiting_longer (v b : ℝ) (hv : 0 < v) (hb : 0 ≤ b) (S p : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ i, p i ≤ 1) (M M' : ℕ) (hM : ∃ i, M ≤ i ∧ i < M' ∧ 0 < p i)
    (hsum : ¬ Summable fun g => S g * lasts (postponed (fun _ => 0) p M) g) :
    Tendsto (fun N => waits v b S p M' N - waits v b S p M N) atTop atTop := by
  obtain ⟨j, hj, hj1, hj2⟩ := hM
  have hq := charge_bounds p h0 h1 M
  -- waiting longer is waiting on top of waiting
  have h2 : ∀ x y : ℕ → ℝ, postponed x (postponed x y M) M' = postponed x y M' := fun x y => by
    funext g
    rcases lt_or_ge g M' with hg | hg
    · rw [postponed_lt _ _ _ _ hg, postponed_lt _ _ _ _ hg]
    · rw [postponed_ge _ _ _ _ hg, postponed_ge _ _ _ _ hg, postponed_ge _ _ M g (by omega)]
  have h3 := (postponing_better v M' S (fun _ => 0) (postponed (fun _ => 0) p M) (fun _ => v)
    (postponed (fun _ => v) (fun _ => v + b) M) hv hS hq.2 (fun i _ => hq.1 i)
    ⟨j, hj1, by rwa [postponed_ge _ _ M j hj]⟩ hsum (fun _ _ => le_rfl)
    (fun g hg => by rw [postponed_ge _ _ M g (by omega)]; linarith)).1
  simp only [h2] at h3
  exact h3

/-- **No plan is best.** Let the sum of the `S g` be infinite, the work add a lasting gain `b > 0`, and its charges be
below one, have a finite sum, and never stop: above zero in infinitely many generations. Then for every plan that
refuses for some number `M` of generations and then works, refusing forever (`M = ⊤`) included, there is one that waits
some number `M'` of generations and is worth more, with a lead that grows without bound. So whatever total is allowed,
waiting for lower charges beats using it up, and refusing for good is beaten as well: there are better and better plans
and no best one. If the charges stop, there is a best plan (`Veil.PriorityControls.best_where_charges_stop`). -/
theorem no_best_plan (v b : ℝ) (hv : 0 < v) (hb : 0 < b) (S p : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i < 1) (hp : Summable p) (hp' : ∃ᶠ i in atTop, 0 < p i) (M : ℕ∞) :
    ∃ M' : ℕ, Tendsto (fun N => waits v b S p M' N - waits v b S p M N) atTop atTop := by
  have hvb : 0 < v + b := by linarith
  rcases eq_or_ne M ⊤ with rfl | hM
  · obtain ⟨P, hP1, _, hP3⟩ := total_chance_falls p h0 (fun i => (h1 i).le) hp
    obtain ⟨M', hM'⟩ := (hP3.eventually (gt_mem_nhds (div_pos hb hvb))).exists
    refine ⟨M', ?_⟩
    simp only [waits_top]
    exact (forever_beaten v b (P M') hvb M' S p hS h0 (fun i => (h1 i).le) (hP1 M')).2 hM' hsum
  · lift M to ℕ using hM
    obtain ⟨j, hj, hj'⟩ := (frequently_atTop.1 hp') M
    have hq := charge_bounds p h0 (fun i => (h1 i).le) M
    have hq1 : ∀ i : ℕ, postponed (fun _ => 0) p M i < 1 := fun i => by
      unfold postponed; split_ifs <;> [exact zero_lt_one; exact h1 i]
    have hle : ∀ i : ℕ, postponed (fun _ => 0) p M i ≤ p i := fun i => by
      unfold postponed; split_ifs <;> [exact h0 i; exact le_rfl]
    obtain ⟨c, hc, hc'⟩ := Veil.prod_bdd_below_of_bdd (postponed (fun _ => 0) p M) hq.1 hq1
      ⟨∑' i, p i, fun t => (sum_le_sum fun i _ => hle i).trans (hp.sum_le_tsum _ fun i _ => h0 i)⟩
    exact ⟨j + 1, waiting_longer v b hv hb.le S p hS h0 (fun i => (h1 i).le) M (j + 1) ⟨j, hj, Nat.lt_succ_self j, hj'⟩
      (still_infinite S _ c hc hS hsum fun g => hc' (g + 1))⟩

/-- **Where the charges have no finite sum, refusing forever is best of the family.** Then every plan that waits and
then works ends the world for certain in a world that nothing else ends, and where the sum of the `S g` is infinite
refusing forever is worth more than each of them from some `N` on, with a lead that grows without bound, whatever the
gain. So within the family it is the finite sum of the charges that decides whether refusing forever is beaten. -/
theorem forever_best (v b : ℝ) (hv : 0 < v) (S p : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (hp : ¬ Summable p) (M : ℕ) :
    Tendsto (lasts (postponed (fun _ => 0) p M)) atTop (𝓝 0) ∧
      Tendsto (fun N => waits v b S p ⊤ N - waits v b S p M N) atTop atTop := by
  have hq := charge_bounds p h0 h1 M
  have h2 : ¬ Summable (postponed (fun _ => 0) p M) := fun h => by
    refine hp ((summable_nat_add_iff M).1 (((summable_nat_add_iff M).2 h).congr fun i => ?_))
    rw [postponed_ge _ _ M _ (Nat.le_add_left M i)]
  have h3 : Tendsto (lasts (postponed (fun _ => 0) p M)) atTop (𝓝 0) := by
    refine (Veil.prod_tendsto_zero_of_not_bdd _ hq.1 hq.2 fun B => ?_).comp (tendsto_add_atTop_nat 1)
    exact (((not_summable_iff_tendsto_nat_atTop_of_nonneg hq.1).1 h2).eventually (eventually_gt_atTop B)).exists
  refine ⟨h3, ?_⟩
  have h4 := (Veil.Tolerance.refusal_worth_more_gains v b 1 (postponed (fun _ => 0) (fun _ => b) M) S _ hS hsum
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop M] with g hg
      rw [postponed_ge _ _ M g hg])) (by rwa [sub_self]) (by linarith)).1
  refine (tendsto_neg_atBot_atTop.comp h4).congr fun N => ?_
  rw [Function.comp_apply, neg_sub, waits_top, waits, total, Veil.Tolerance.worked]
  congr 1
  refine sum_congr rfl fun g _ => ?_
  unfold postponed
  split_ifs <;> ring

/-! ### 4. A world that ends anyway -/

/-- **A price, not an order.** Let the sum of the `S g` be finite, `G`. A plan that gives the first generation `b` more
and ends the world at once with chance `P` is worth at least as much over the whole future exactly when
`P ≤ S 0 * b / (v * G + S 0 * b)`: a gain to one generation has an exact price in the chance of a harm, the smaller the
longer the world would last. -/
theorem one_gain_price (v b P : ℝ) (S : ℕ → ℝ) (hsum : Summable S)
    (hpos : 0 < v * ∑' g, S g + S 0 * b) :
    ∑' g, S g * 1 * v ≤ ∑' g, S g * (1 - P) * (v + if g = 0 then b else 0) ↔
      P ≤ S 0 * b / (v * ∑' g, S g + S 0 * b) := by
  have h1 : Summable fun g => S g * (if g = 0 then b else 0) :=
    summable_of_hasFiniteSupport ((Set.finite_singleton 0).subset fun g hg => by
      rw [Set.mem_singleton_iff]
      by_contra h
      exact hg (by dsimp only; rw [ite_eq_right h, mul_zero]))
  have h2 : ∑' g, S g * (if g = 0 then b else 0) = S 0 * b := by
    rw [tsum_eq_single 0 fun g hg => by rw [ite_eq_right hg, mul_zero], ite_eq_left rfl]
  have h3 : ∑' g, S g * (1 - P) * (v + if g = 0 then b else 0) = (1 - P) * (v * ∑' g, S g + S 0 * b) := by
    rw [← h2, ← tsum_mul_left, ← (hsum.mul_left v).tsum_add h1, ← tsum_mul_left]
    exact tsum_congr fun g => by ring
  rw [h3, le_div_iff₀ hpos, tsum_congr fun g => show S g * 1 * v = v * S g by ring, tsum_mul_left]
  constructor <;> intro h <;> linarith

/-- **The price in a world with only natural hazards.** At a chance of `1` in `87,000` a year that nature ends the world
and `25` years a generation the expected number of generations is `3,480`. A gain of a tenth to one generation is then
worth a chance of a world-ending harm of `2.87` in `100,000` if that generation lives for certain (`S 0 = 1`), and never
more than `2.9` in `100,000`. -/
theorem worked_price (v b s : ℝ) (hv : 0 < v) (hb : b = v / 10) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (87000 : ℝ) / 25 = 3480 ∧ s * b / (v * 3480 + s * b) ≤ 29 / 1000000 ∧
      |1 * b / (v * 3480 + 1 * b) - 287 / 10000000| ≤ 1 / 10000000 := by
  subst hb
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hs1 hv.le, mul_nonneg hs0 hv.le]
  · have h1 : 1 * (v / 10) / (v * 3480 + 1 * (v / 10)) = 1 / 34801 := by field_simp; norm_num
    rw [h1, abs_le]
    norm_num

/-! ### 5. The chooser who looks at the worst-off generation -/

/-- **The worst-off generation.** Let a chooser look only at the generation with the lowest prospect, `S g * q g * w g`.
Let the `S g` fall to `s > 0`, so that a world without the risk has a chance of lasting for good, let lives under `y`
come to be worth `W > 0`, and let no generation's life under `x` be worth less than that. If `P x < P y`, the worst-off
generation under `x` has the better prospect. That no early life under `x` is worth less than the late ones is needed
(`Veil.PriorityControls.worst_off_needs_level`): this chooser does not postpone work with a lasting gain and a chance of
at most `b / (v + b)`, since the generations that wait would be the worst off. -/
theorem worst_off_first (s W Px Py : ℝ) (S qx qy wx wy : ℕ → ℝ) (hs : 0 < s) (hW : 0 < W) (hS : Antitone S)
    (hSlim : Tendsto S atTop (𝓝 s)) (hqx : Antitone qx) (hqxlim : Tendsto qx atTop (𝓝 (1 - Px)))
    (hqy : ∀ g, 0 ≤ qy g) (hqylim : Tendsto qy atTop (𝓝 (1 - Py))) (hP : Px < Py) (hwx : ∀ g, W ≤ wx g)
    (hwy : ∀ g, 0 ≤ wy g) (hwylim : Tendsto wy atTop (𝓝 W)) :
    ⨅ g, S g * qy g * wy g < ⨅ g, S g * qx g * wx g := by
  have hS' : ∀ g, s ≤ S g := hS.le_of_tendsto hSlim
  have hy1 : 0 ≤ 1 - Py := ge_of_tendsto' hqylim hqy
  have h1 : ⨅ g, S g * qy g * wy g ≤ s * (1 - Py) * W :=
    ge_of_tendsto' ((hSlim.mul hqylim).mul hwylim) fun g => ciInf_le ⟨0, by
      rintro _ ⟨k, rfl⟩
      exact mul_nonneg (mul_nonneg (hs.le.trans (hS' k)) (hqy k)) (hwy k)⟩ g
  have h2 : s * (1 - Px) * W ≤ ⨅ g, S g * qx g * wx g := le_ciInf fun g => by
    have h3 : 1 - Px ≤ qx g := hqx.le_of_tendsto hqxlim g
    have h4 : 0 ≤ 1 - Px := by linarith
    exact mul_le_mul (mul_le_mul (hS' g) h3 h4 (hs.le.trans (hS' g))) (hwx g) hW.le
      (mul_nonneg (hs.le.trans (hS' g)) (h4.trans h3))
  have h5 : s * (1 - Py) * W < s * (1 - Px) * W :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hs) hW
  linarith

end Veil.Priority
