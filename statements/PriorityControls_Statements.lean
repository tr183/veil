/-
veil: release 57, negative controls for `Veil.Priority` (Section 10, severe harm first). STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/PriorityControls.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Priority

/-!
# Veil.PriorityControls: what each premise is for

In every example plan `x` has the smaller chance of a world-ending harm, or an equal one where that is the premise
dropped, and `y` is worth more all the same.
1. `Veil.Priority.severe_harm_first` and `passing_gain_loses` need the infinite sum of the `S g` (`needs_infinite_sum`),
   a gain with a finite sum (`needs_passing_gain`), a life worth at least a fixed `v > 0` (`needs_positive_floor`), and
   a harm that ends the world or is felt in every later generation: one from which the world recovers has a price
   (`passing_harm_has_a_price`).
2. `Veil.Priority.postponing_better` needs that the expected number of generations under the work is infinite
   (`waiting_needs_lasting`). `Veil.Priority.no_best_plan` needs charges that never stop: `best_where_charges_stop`.
   Its premises can be met together: `no_best_plan_example`.
3. `Veil.Priority.worst_off_first` needs that no generation under `x` is worth less than the later ones
   (`worst_off_needs_level`).
4. A chooser with a bounded valuation of the whole sum, not of each generation's life, need not rank by the chances
   (`bounded_whole_can_differ`).
-/

open Filter Finset
open scoped Topology
open Veil.Priority

namespace Veil.PriorityControls

/-- (helper) The powers of one half from the second on add up to less than one half. -/
theorem half_sum (n : ℕ) : ∑ g ∈ range n, (1 / 2 : ℝ) ^ (g + 1 + 1) < 1 / 2 := by
  sorry

/-- (helper) A gain to the first generation only. -/
theorem first_only (w : ℕ → ℝ) (c : ℝ) : {g : ℕ | w g < if g = 0 then c else w g}.Finite := by
  sorry

/-- **The infinite sum is needed.** With a hazard of `1 / 2` a generation from elsewhere, a plan that ends the world
with chance `1 / 10` and gives the first generation ten times as much is worth more, for every `N` from one on. The
expected number of generations is finite, and that makes a price. -/
theorem needs_infinite_sum : ∃ S wy : ℕ → ℝ, (∀ g, 0 < S g) ∧ Summable S ∧ {g | (1 : ℝ) < wy g}.Finite ∧
    ∀ N, 1 ≤ N → total S (fun _ => 1) (fun _ => 1) N < total S (fun _ => 1 - 1 / 10) wy N := by
  sorry

/-- **A gain that lasts is not covered.** Where nothing else ends the world, a work that doubles what every generation
is worth and ends the world with chance `1 / 4 < b / (v + b) = 1 / 2` is worth more for every `N` from one on
(`Veil.Tolerance.total_enough`). -/
theorem needs_passing_gain : ¬ Summable (fun _ : ℕ => (1 : ℝ) * max 0 (2 - 1)) ∧
    ∀ N, 1 ≤ N → total (fun _ => 1) (fun _ => 1) (fun _ => 1) N <
      total (fun _ => 1) (fun _ => 1 - 1 / 4) (fun _ => 2) N := by
  sorry

/-- **A life worth at least a fixed amount is needed.** Where nothing else ends the world but what a life is worth falls
to zero, halving with each generation, a plan that ends the world with chance `1 / 2` and gives ten to the first
generation is worth more for every `N` from one on, although every life is worth something. -/
theorem needs_positive_floor : (∀ g : ℕ, (0 : ℝ) < (1 / 2) ^ (g + 1)) ∧
    {g : ℕ | (1 / 2 : ℝ) ^ (g + 1) < if g = 0 then 10 else (1 / 2) ^ (g + 1)}.Finite ∧
    ∀ N, 1 ≤ N → total (fun _ => 1) (fun _ => 1) (fun g => (1 / 2) ^ (g + 1)) N <
      total (fun _ => 1) (fun _ => 1 - 1 / 2) (fun g => if g = 0 then 10 else (1 / 2) ^ (g + 1)) N := by
  sorry

/-- **A harm from which the world recovers has a price.** Let nothing end the world under either plan. If `y` gives one
generation a hundred times what a life is worth and takes from the next one everything, `y` leads by `98` lives' worth
for every `N` from two on: a loss to one generation, however severe, is weighed against a gain. -/
theorem passing_harm_has_a_price (N : ℕ) (hN : 2 ≤ N) :
    total (fun _ => 1) (fun _ => 1) (fun g => if g = 0 then 100 else if g = 1 then 0 else 1) N -
      total (fun _ => 1) (fun _ => 1) (fun _ => 1) N = 98 := by
  sorry

/-- **Waiting needs a work that may last.** With a charge of `1 / 2` in every generation the work ends the world for
certain, and so does the plan that waits one generation. If the work gives the first generation ten times as much, doing
it at once is worth more for every `N` from one on: a sum below two for waiting, five from the first generation for not
waiting. So `P y < 1`, or an infinite expected number of generations under `y`, is a premise. -/
theorem waiting_needs_lasting : ¬ Summable (fun _ : ℕ => (1 : ℝ)) ∧
    Tendsto (lasts fun _ => 1 / 2) atTop (𝓝 (1 - 1)) ∧
    ∀ N, 1 ≤ N → total (fun _ => 1) (lasts (postponed (fun _ => 0) (fun _ => 1 / 2) (1 : ℕ)))
      (postponed (fun _ => 1) (fun g => if g = 0 then 10 else 1) (1 : ℕ)) N <
        total (fun _ => 1) (lasts fun _ => 1 / 2) (fun g => if g = 0 then 10 else 1) N := by
  sorry

/-- **Where the charges stop there is a best plan.** If the work has a charge above zero in each of its first `m`
generations and none after, the plan that waits `m` generations and then works is worth at least as much from some `N`
on as every other plan of the family, refusing forever included. -/
theorem best_where_charges_stop (v b : ℝ) (hv : 0 < v) (hb : 0 ≤ b) (S p : ℕ → ℝ) (hS : ∀ g, 0 ≤ S g)
    (hsum : ¬ Summable S) (h1 : ∀ i, p i < 1) (m : ℕ) (hp : ∀ i < m, 0 < p i) (hp' : ∀ i, m ≤ i → p i = 0) (M : ℕ∞) :
    ∀ᶠ N in atTop, waits v b S p M N ≤ waits v b S p m N := by
  sorry

/-- **The premises of `Veil.Priority.no_best_plan` can be met together.** Where nothing else ends the world, a work that
gives a lasting tenth and has a charge of `1 / 2`, then `1 / 4`, `1 / 8`, and so on: no plan that waits is best, and
refusing forever is not. -/
theorem no_best_plan_example (M : ℕ∞) : ∃ M' : ℕ, Tendsto (fun N =>
    waits 1 (1 / 10) (fun _ => 1) (fun i => (1 / 2) ^ (i + 1)) M' N -
      waits 1 (1 / 10) (fun _ => 1) (fun i => (1 / 2) ^ (i + 1)) M N) atTop atTop := by
  sorry

/-- **The worst-off generation: a level that all have is needed.** Where nothing else ends the world, `v = b = 1`: `x`
waits one generation, after which the work has no charge left, and `y` works at once with chance `1 / 10`. The lowest
prospect is `1` under `x`, that of the generation that waited, and `9 / 5` under `y`. -/
theorem worst_off_needs_level : (0 : ℝ) < 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1 / (1 + 1) ∧
    ⨅ g : ℕ, (1 : ℝ) * 1 * (if g = 0 then 1 else 2) = 1 ∧ ⨅ _g : ℕ, (1 : ℝ) * (1 - 1 / 10) * 2 = 9 / 5 := by
  sorry

/-- **A bounded valuation of the whole need not rank by the chances.** Let each generation be worth `1`, let the whole
be worth `s / (1 + s)` if the sum is `s`, and let nothing else end the world. Under `x` the world ends at the start with
chance `1 / 10`; under `y` it ends after nine generations with chance `2 / 10`. From nine generations on `y` is worth
more to this chooser: a harm that comes late costs it little. If `x` is safe, it is worth more for every bounded
valuation (`Veil.Tolerance.bounded_worth`). -/
theorem bounded_whole_can_differ (N : ℕ) (hN : 9 ≤ N) :
    1 / 10 * ((0 : ℝ) / (1 + 0)) + 9 / 10 * (N / (1 + N)) < 2 / 10 * (9 / (1 + 9)) + 8 / 10 * ((N : ℝ) / (1 + N)) := by
  sorry

end Veil.PriorityControls
