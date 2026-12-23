/-
veil: release 57, severe harm first, derived from the veil (Section 10, "What bounds the choice of a tolerance"; used in
Sections 1.1 and 15). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/Priority.lean` repeats every statement word for word. Helper lemmas carry docstrings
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
  sorry

/-- (helper) A lead that grows without bound is a lead from some `N` on. -/
theorem lead_eventually (A B : ℕ → ℝ) (h : Tendsto (fun N => A N - B N) atTop atTop) : ∀ᶠ N in atTop, B N < A N := by
  sorry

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
  sorry

/-- (helper) A gain in only finitely many generations has a finite sum. -/
theorem gain_summable (S wx wy : ℕ → ℝ) (h : {g | wx g < wy g}.Finite) :
    Summable fun g => S g * max 0 (wy g - wx g) := by
  sorry

/-- **No gain to a limited number of generations outweighs it.** The premise on the gain in `severe_harm_first` holds
where `y` gives more than `x` in only finitely many generations, however many and however much. -/
theorem passing_gain_loses (v Px Py : ℝ) (S qx qy wx wy : ℕ → ℝ) (hv : 0 < v) (hS : ∀ g, 0 ≤ S g)
    (hsum : ¬ Summable S) (hqx : Tendsto qx atTop (𝓝 (1 - Px))) (hqy : Tendsto qy atTop (𝓝 (1 - Py))) (hP : Px < Py)
    (hy : ∀ g, 0 ≤ qy g) (hwx : ∀ g, v ≤ wx g) (hgain : {g | wx g < wy g}.Finite) :
    Tendsto (fun N => total S qx wx N - total S qy wy N) atTop atTop ∧
      ∀ᶠ N in atTop, total S qy wy N < total S qx wx N := by
  sorry

/-- **No attitude to risk enters.** Let a generation live at level `lx g` under `x`, at least `m`, and at `ly g` under
`y`, higher than under `x` in only finitely many generations. Then every chooser, whatever increasing valuation `u` of a
generation's life it has, ranks `x` first, if living at level `m` is worth more to it than not living (`0`). -/
theorem every_valuation (m Px Py : ℝ) (S qx qy lx ly : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S)
    (hqx : Tendsto qx atTop (𝓝 (1 - Px))) (hqy : Tendsto qy atTop (𝓝 (1 - Py))) (hP : Px < Py) (hy : ∀ g, 0 ≤ qy g)
    (hlx : ∀ g, m ≤ lx g) (hgain : {g | lx g < ly g}.Finite) (u : ℝ → ℝ) (hu : Monotone u) (hm : 0 < u m) :
    Tendsto (fun N => total S qx (fun g => u (lx g)) N - total S qy (fun g => u (ly g)) N) atTop atTop ∧
      ∀ᶠ N in atTop, total S qy (fun g => u (ly g)) N < total S qx (fun g => u (lx g)) N := by
  sorry

/-- **A harm that the world survives, if its loss lasts.** Let the chance `P < 1` of an end be the same under both
plans, and let `y` bring a harm that leaves every generation from some point on worse off than under `x` by at least
`d > 0`. Then `x` comes first in the same way, whatever `y` gives to the generations before that point. A harm from
which the world recovers has a price instead (`Veil.PriorityControls.passing_harm_has_a_price`). -/
theorem lasting_loss_loses (d P : ℝ) (S q wx wy : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S)
    (hq : Tendsto q atTop (𝓝 (1 - P))) (hP : P < 1) (hd : 0 < d) (hloss : ∀ᶠ g in atTop, wy g + d ≤ wx g) :
    Tendsto (fun N => total S q wx N - total S q wy N) atTop atTop ∧
      ∀ᶠ N in atTop, total S q wy N < total S q wx N := by
  sorry

/-- (helper) The expected worth of the first `N` generations, with the chance of living in generation `g` split into
the chance of `E g` and the chance of `H g` given `E g`. -/
theorem expected_total {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (E H : ℕ → Set Ω)
    (hE : ∀ g, MeasurableSet (E g)) (hH : ∀ g, MeasurableSet (H g)) (w : ℕ → ℝ) (N : ℕ) :
    ∫ ω, ∑ g ∈ range N, (E g ∩ H g).indicator (fun _ => w g) ω ∂μ =
      total (fun g => μ.real (E g)) (fun g => (μ[|E g]).real (H g)) w N := by
  sorry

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
  sorry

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
  sorry

/-- (helper) The first `M` generations of `postponed x y M`. -/
theorem postponed_lt (x y : ℕ → ℝ) (M g : ℕ) (h : g < M) : postponed x y M g = x g := by
  sorry

/-- (helper) `postponed x y M` from generation `M` on. -/
theorem postponed_ge (x y : ℕ → ℝ) (M g : ℕ) (h : M ≤ g) : postponed x y M g = y g := by
  sorry

/-- (helper) Every factor of `lasts` lies between `0` and `1`, so it falls. -/
theorem lasts_antitone (p : ℕ → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) : Antitone (lasts p) := by
  sorry

/-- (helper) From generation `M` on, the charges of the first `M` generations are a common factor. -/
theorem lasts_split (p : ℕ → ℝ) (M g : ℕ) (h : M ≤ g) :
    lasts p g = (∏ i ∈ range M, (1 - p i)) * ∏ i ∈ Ico M (g + 1), (1 - p i) := by
  sorry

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
  sorry

/-- (helper) Where the chance of lasting stays above a positive number, the expected number of generations stays
infinite. -/
theorem still_infinite (S q : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S)
    (hq : ∀ g, c ≤ q g) : ¬ Summable fun g => S g * q g := by
  sorry

/-- **Waiting is better where the work's chance is below one.** `postponing_better` with its premise on the sum put as
the priority's: the sum of the `S g` is infinite, and the chance `P` that the work ever ends the world is below one. -/
theorem postponing_better_lasting (v P : ℝ) (M : ℕ) (S r p a w : ℕ → ℝ) (hv : 0 < v) (hS : ∀ g, 0 ≤ S g)
    (hsum : ¬ Summable S) (hp0 : ∀ i, 0 ≤ p i) (hp : ∀ i, p i ≤ 1) (hlim : Tendsto (lasts p) atTop (𝓝 (1 - P)))
    (hP : P < 1) (hr : ∀ i < M, r i ≤ p i) (hr' : ∃ i < M, r i < p i) (ha : ∀ g < M, v ≤ a g)
    (hw : ∀ g, M ≤ g → v ≤ w g) :
    Tendsto (fun N => total S (lasts (postponed r p M)) (postponed a w M) N - total S (lasts p) w N) atTop atTop ∧
      ∀ᶠ N in atTop, total S (lasts p) w N < total S (lasts (postponed r p M)) (postponed a w M) N := by
  sorry

/-! ### 3. Refusing forever is beaten too, and no plan is best -/

/-- (definition) The worth of the first `N` generations under the plan that refuses the work for the first `M`
generations and does it from then on, with charge `p i` in generation `i` and none while it is refused. A generation is
worth `v` without the work and `v + b` with it. `M = ⊤` refuses forever (`waits_top`). The charge is what the work adds:
a hazard that refusing carries too belongs to `S g`. -/
def waits (v b : ℝ) (S p : ℕ → ℝ) (M : ℕ∞) (N : ℕ) : ℝ :=
  total S (lasts (postponed (fun _ => 0) p M)) (postponed (fun _ => v) (fun _ => v + b) M) N

/-- **`M = ⊤` refuses forever.** Its worth is `Veil.Tolerance.refused`. -/
theorem waits_top (v b : ℝ) (S p : ℕ → ℝ) (N : ℕ) : waits v b S p ⊤ N = Veil.Tolerance.refused v S N := by
  sorry

/-- (helper) The charges of a plan that waits lie between `0` and `1`. -/
theorem charge_bounds (p : ℕ → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (M : ℕ) :
    (∀ i, 0 ≤ postponed (fun _ => 0) p M i) ∧ ∀ i, postponed (fun _ => 0) p M i ≤ 1 := by
  sorry

/-- **Waiting brings the chance as low as one likes.** If the charges have a finite sum, the plan that waits `M`
generations ends the world with a chance `P M`, at most the sum of the charges from `M` on, and `P M` falls to zero as
`M` grows. -/
theorem total_chance_falls (p : ℕ → ℝ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (hsum : Summable p) :
    ∃ P : ℕ → ℝ, (∀ M : ℕ, Tendsto (lasts (postponed (fun _ => 0) p M)) atTop (𝓝 (1 - P M))) ∧
      (∀ M, 0 ≤ P M ∧ P M ≤ ∑' i, p (i + M)) ∧ Tendsto P atTop (𝓝 0) := by
  sorry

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
  sorry

/-- **Each further wait that saves a charge is better.** Of two plans that refuse for `M` and for `M' > M` generations
and then work, let the longer wait save a charge above zero. If the expected number of generations under the shorter one
is infinite, the longer is worth more, with a lead that grows without bound. This is `postponing_better` inside the
family. -/
theorem waiting_longer (v b : ℝ) (hv : 0 < v) (hb : 0 ≤ b) (S p : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ i, p i ≤ 1) (M M' : ℕ) (hM : ∃ i, M ≤ i ∧ i < M' ∧ 0 < p i)
    (hsum : ¬ Summable fun g => S g * lasts (postponed (fun _ => 0) p M) g) :
    Tendsto (fun N => waits v b S p M' N - waits v b S p M N) atTop atTop := by
  sorry

/-- **No plan is best.** Let the sum of the `S g` be infinite, the work add a lasting gain `b > 0`, and its charges be
below one, have a finite sum, and never stop: above zero in infinitely many generations. Then for every plan that
refuses for some number `M` of generations and then works, refusing forever (`M = ⊤`) included, there is one that waits
some number `M'` of generations and is worth more, with a lead that grows without bound. So whatever total is allowed,
waiting for lower charges beats using it up, and refusing for good is beaten as well: there are better and better plans
and no best one. If the charges stop, there is a best plan (`Veil.PriorityControls.best_where_charges_stop`). -/
theorem no_best_plan (v b : ℝ) (hv : 0 < v) (hb : 0 < b) (S p : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i < 1) (hp : Summable p) (hp' : ∃ᶠ i in atTop, 0 < p i) (M : ℕ∞) :
    ∃ M' : ℕ, Tendsto (fun N => waits v b S p M' N - waits v b S p M N) atTop atTop := by
  sorry

/-- **Where the charges have no finite sum, refusing forever is best of the family.** Then every plan that waits and
then works ends the world for certain in a world that nothing else ends, and where the sum of the `S g` is infinite
refusing forever is worth more than each of them from some `N` on, with a lead that grows without bound, whatever the
gain. So within the family it is the finite sum of the charges that decides whether refusing forever is beaten. -/
theorem forever_best (v b : ℝ) (hv : 0 < v) (S p : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g) (hsum : ¬ Summable S)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (hp : ¬ Summable p) (M : ℕ) :
    Tendsto (lasts (postponed (fun _ => 0) p M)) atTop (𝓝 0) ∧
      Tendsto (fun N => waits v b S p ⊤ N - waits v b S p M N) atTop atTop := by
  sorry

/-! ### 4. A world that ends anyway -/

/-- **A price, not an order.** Let the sum of the `S g` be finite, `G`. A plan that gives the first generation `b` more
and ends the world at once with chance `P` is worth at least as much over the whole future exactly when
`P ≤ S 0 * b / (v * G + S 0 * b)`: a gain to one generation has an exact price in the chance of a harm, the smaller the
longer the world would last. -/
theorem one_gain_price (v b P : ℝ) (S : ℕ → ℝ) (hsum : Summable S)
    (hpos : 0 < v * ∑' g, S g + S 0 * b) :
    ∑' g, S g * 1 * v ≤ ∑' g, S g * (1 - P) * (v + if g = 0 then b else 0) ↔
      P ≤ S 0 * b / (v * ∑' g, S g + S 0 * b) := by
  sorry

/-- **The price in a world with only natural hazards.** At a chance of `1` in `87,000` a year that nature ends the world
and `25` years a generation the expected number of generations is `3,480`. A gain of a tenth to one generation is then
worth a chance of a world-ending harm of `2.87` in `100,000` if that generation lives for certain (`S 0 = 1`), and never
more than `2.9` in `100,000`. -/
theorem worked_price (v b s : ℝ) (hv : 0 < v) (hb : b = v / 10) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (87000 : ℝ) / 25 = 3480 ∧ s * b / (v * 3480 + s * b) ≤ 29 / 1000000 ∧
      |1 * b / (v * 3480 + 1 * b) - 287 / 10000000| ≤ 1 / 10000000 := by
  sorry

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
  sorry

end Veil.Priority
