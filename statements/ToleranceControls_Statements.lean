/-
veil: release 56, negative controls for `Veil.Tolerance` (Section 10, what bounds the choice of a tolerance). STATEMENTS,
23 December 2026.
Every proof here is `sorry`. The proof file `Veil/ToleranceControls.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Tolerance

/-!
# Veil.ToleranceControls: what each premise is for

1. Fact (ii) needs the infinite sum of the `S g`: `needs_infinite_sum` (a work that ends the world for certain, and is
   worth more all the same). It does not need a chance of lasting for good: `lasting_not_needed`.
2. Fact (i), and the word "every" in `Veil.Tolerance.whole_future_every`, need `q` to fall: `needs_falling`,
   `every_needs_falling`.
3. A total past `b / (v + b)` can be accepted over a finite stretch: `finite_stretch`.
4. Gains that fall to zero: `fading_needs_infinite_sum`.
5. Every role: `needs_safe_refusal`; with weight on the worst role the sharing counts, `sharing_counts`.
-/

open Filter Finset
open scoped Topology
open Veil.Tolerance

namespace Veil.ToleranceControls

/-- (helper) The sum of the powers of one half, from the first on. -/
theorem half_powers : Summable (fun g : ℕ => (1 / 2 : ℝ) ^ (g + 1)) ∧ ∑' g : ℕ, (1 / 2 : ℝ) ^ (g + 1) = 1 := by
  sorry

/-- **Fact (ii) needs an infinite sum.** With `v = b = 1`, a hazard of `1 / 2` a generation from elsewhere, and `1 / 3`
from the work, the work brings a catastrophe for certain in a world that nothing else ends (`P = 1 > b / (v + b)`), and
it is worth at least as much as refusing for every `N`. -/
theorem needs_infinite_sum : ∃ S q : ℕ → ℝ, (∀ g, 0 < S g) ∧ Summable S ∧ Antitone q ∧ (∀ g, 0 ≤ q g ∧ q g ≤ 1) ∧
    Tendsto q atTop (𝓝 (1 - 1)) ∧ (1 : ℝ) / (1 + 1) < 1 ∧ ∀ N, refused 1 S N ≤ worked 1 (fun _ => 1) S q N := by
  sorry

/-- **A chance of lasting for good is not needed.** With `S g = 1 / (g + 1)` the world ends for certain when the work is
refused, and the expected number of generations is infinite all the same: every work whose total passes `b / (v + b)`
is refused from some `N` on. -/
theorem lasting_not_needed (v b P : ℝ) (hvb : 0 < v + b) (hP : b / (v + b) < P) (q : ℕ → ℝ)
    (hlim : Tendsto q atTop (𝓝 (1 - P))) :
    Tendsto (fun g : ℕ => 1 / ((g : ℝ) + 1)) atTop (𝓝 0) ∧
      ∀ᶠ N in atTop,
        worked v (fun _ => b) (fun g => 1 / ((g : ℝ) + 1)) q N < refused v (fun g => 1 / ((g : ℝ) + 1)) N := by
  sorry

/-- **Fact (i) needs `q` to fall.** If the chance that the work has brought no catastrophe could rise again, a limit of
`1` (`P = 0`) would allow a first generation that is lost for certain. -/
theorem needs_falling : ∃ q : ℕ → ℝ, (∀ g, 0 ≤ q g ∧ q g ≤ 1) ∧ Tendsto q atTop (𝓝 (1 - 0)) ∧
    worked 1 (fun _ => 1) (fun _ => 1) q 1 < refused 1 (fun _ => 1) 1 := by
  sorry

/-- **"For every `N`" in (iii) needs `q` to fall.** With the same `q` and a hazard of `1 / 2` from elsewhere, the work
is worth as much as refusing over the whole future and less over the first generation. -/
theorem every_needs_falling : ∃ q : ℕ → ℝ, (∀ g, 0 ≤ q g ∧ q g ≤ 1) ∧
    ∑' g : ℕ, (1 / 2 : ℝ) ^ (g + 1) * 1 ≤ ∑' g : ℕ, (1 / 2 : ℝ) ^ (g + 1) * q g * (1 + 1) ∧
    worked 1 (fun _ => 1) (fun g => (1 / 2) ^ (g + 1)) q 1 < refused 1 (fun g => (1 / 2) ^ (g + 1)) 1 := by
  sorry

/-- **Over a finite stretch a total past the limit can be worth it.** With `v = b = 1`, nothing else that ends the
world, and a hazard of `1 / 10` a generation, `P = 1`, and the work leads over the first five generations. -/
theorem finite_stretch : Tendsto (fun g : ℕ => (1 - 1 / 10 : ℝ) ^ (g + 1)) atTop (𝓝 (1 - 1)) ∧
    refused 1 (fun _ => 1) 5 < worked 1 (fun _ => 1) (fun _ => 1) (fun g => (1 - 1 / 10) ^ (g + 1)) 5 := by
  sorry

/-- **Gains that fall to zero: the infinite sum is needed.** With a hazard of `1 / 2` a generation from elsewhere,
`v = 1`, and gains `(1 / 2) ^ g`, a total of `P = 1 / 4` is accepted over the whole future. -/
theorem fading_needs_infinite_sum : Tendsto (fun g : ℕ => (1 / 2 : ℝ) ^ g) atTop (𝓝 0) ∧
    ∑' g : ℕ, (1 / 2 : ℝ) ^ (g + 1) * 1 < ∑' g : ℕ, (1 / 2 : ℝ) ^ (g + 1) * (1 - 1 / 4) * (1 + (1 / 2) ^ g) := by
  sorry

/-- **The limit for a role needs a safe refusal.** A role that gains nothing accepts only `P = 0` beside a safe refusal;
beside a refusal that carries a chance `1 / 2` it accepts a work that carries `1 / 2` too. -/
theorem needs_safe_refusal : (0 : ℝ) / (1 + 0) < 1 / 2 ∧ (1 - 1 / 2 : ℝ) * 1 ≤ (1 - 1 / 2) * (1 + 0) := by
  sorry

/-- **With weight on the worst role, the sharing counts.** Ten roles with stakes of `1`, nine of which gain `1 / 9`: a
chooser that gives weight `1 / 2` to the worst role and `1 / 2` to an equal chance of every role refuses `P = 1 / 11`,
and accepts it if the same gain is shared equally. -/
theorem sharing_counts :
    1 / 2 * (((1 : ℝ) - 1 / 11) * 0 - 1 / 11 * 1) +
        1 / 2 * ((9 * ((1 - 1 / 11) * (1 / 9) - 1 / 11 * 1) + ((1 - 1 / 11) * 0 - 1 / 11 * 1)) / 10) < 0 ∧
      0 ≤ 1 / 2 * (((1 : ℝ) - 1 / 11) * (1 / 10) - 1 / 11 * 1) +
        1 / 2 * (10 * ((1 - 1 / 11) * (1 / 10) - 1 / 11 * 1) / 10) := by
  sorry

end Veil.ToleranceControls
