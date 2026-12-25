/-
veil: release 47, negative controls for `Veil.Studies` and `Veil.StudiesB` (supplement Section S11 and the catalog's Section 3.4). STATEMENTS, 9 December 2026.
Every proof here is `sorry`. The proof file `Veil/StudiesControls.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Veil.StudiesB

/-!
# Negative controls for `Veil.Studies` and `Veil.StudiesB` (supplement Section S11 and the catalog's Section 3.4)

veil: release 47. Each control is a true statement, the negation of a nearby claim: a premise of a statement of the
two modules dropped (every other premise kept), or a least size raised by one. Its docstring names the instance.

* Zero-event bounds: `zero_bound_needs_b_le_one`, `no_observer_at_bound`.
* Boole and conditioning: `boole_needs_nonneg`, `conditional_needs_inclusion`, `reopen_needs_route`.
* Recognizability, sensitivity and observed rates: `accuracy_needs_c_le_one`, `true_rate_needs_floor`,
  `observed_needs_w_le_u`.
* Trends and the continuum: `summable_needs_c_ne_zero`, `maximizer_needs_V_ge_one`.
* The least plans are least, not less: `study1_least_tight`, `study4_least_tight`, `study5_least_tight`,
  `study6_least_tight`.
-/

open scoped BigOperators

namespace Veil.StudiesControls

open Veil Veil.Final Veil.Studies Veil.StudiesB

/-! ## Zero-event bounds -/

/-- **Control for `Veil.Studies.zero_bound_le_iff`: the bound `b` must be at most `1`.** At `α = 1/20`, `n = 2` and
`b = 3`, the zero-event bound `1 − α^(1/2)` is at most `3`, but `(1 − 3)^2 = 4` is not at most `1/20`. -/
theorem zero_bound_needs_b_le_one :
    (0 : ℕ) < 2 ∧ (0 : ℝ) < 1 / 20 ∧ ¬ ((3 : ℝ) ≤ 1) ∧
    ¬ ((1 - (1 / 20 : ℝ) ^ ((1 : ℝ) / (2 : ℕ)) ≤ 3) ↔ (1 - 3 : ℝ) ^ 2 ≤ 1 / 20) := by
  sorry

/-- (helper) A rule valid at `95%` with value `1/10⁶` on `N` units, for any `N` at which `(1 − 10⁻⁶)^N ≤ 1/20`: its
failure is `(1 − x)^N` at rates above `10⁻⁶` and `0` below. -/
theorem valid_at_one_in_a_million (N : ℕ) (hN : (1 - 1 / 10 ^ 6 : ℝ) ^ N ≤ 1 / 20) :
    ∃ (b : ℝ) (fail : ℝ → ℝ), (∀ x, 0 < x → x < 1 → b < x → (1 - x) ^ N ≤ fail x) ∧
      (∀ x, 0 < x → x < 1 → fail x ≤ 1 / 20) ∧ ¬ (1 / 10 ^ 6 < b) := by
  sorry

/-- **Control for `Veil.Studies.no_observer_fewer_units`: the count must be below `2,995,731`.** At `N = 2,995,731` the
value `b = 10⁻⁶` is valid at `95%` (its failure, `(1 − x)^N` at rates above `10⁻⁶` and `0` below, is at least
`(1 − x)^N` whenever `b < x` and at most `1/20`), and it is not above `10⁻⁶`. -/
theorem no_observer_at_bound :
    ∃ (b : ℝ) (fail : ℝ → ℝ), (∀ x, 0 < x → x < 1 → b < x → (1 - x) ^ 2995731 ≤ fail x) ∧
      (∀ x, 0 < x → x < 1 → fail x ≤ 1 / 20) ∧ ¬ (1 / 10 ^ 6 < b) := by
  sorry

/-! ## Boole and conditioning -/

/-- **Control for `Veil.Studies.all_pass_ge`: the law must be nonnegative.** On two outcomes with weights `2` and `−1`
(total `1`), two gates that pass only on the first each pass with weight `2`; Boole's form would give all passing at
least `1 − 2·(1 − 2) = 3`, but they pass together with weight `2`. -/
theorem boole_needs_nonneg :
    ∃ (P : Fin 2 → ℝ) (pass : Fin 2 → Fin 2 → Bool) (q : Fin 2 → ℝ), ∑ ω, P ω = 1 ∧
      (∀ i, q i ≤ ∑ ω, P ω * (if pass i ω then 1 else 0)) ∧ ¬ (∀ ω, 0 ≤ P ω) ∧
      ¬ (1 - ∑ i, (1 - q i) ≤ ∑ ω, P ω * (if ∀ i, pass i ω = true then 1 else 0)) := by
  sorry

/-- **Control for `Veil.Studies.study12_conditional`: equality needs every failure inside the class.** On two outcomes
of chance `1/2` each, with the failure on the second and the class on the first, the failure's chance within the class
is `0` while the failure's chance over the class's chance is `1`. -/
theorem conditional_needs_inclusion :
    ¬ (∀ ω : Fin 2, ![false, true] ω = true → ![true, false] ω = true) ∧
    (∑ ω : Fin 2, if ![false, true] ω = true ∧ ![true, false] ω = true then (1 / 2 : ℝ) else 0) /
        (∑ ω : Fin 2, if ![true, false] ω = true then (1 / 2 : ℝ) else 0) ≠
      (∑ ω : Fin 2, if ![false, true] ω = true then (1 / 2 : ℝ) else 0) /
        (∑ ω : Fin 2, if ![true, false] ω = true then (1 / 2 : ℝ) else 0) := by
  sorry

/-- **Control for `Veil.StudiesB.study8_reopen`: a reopening must need a successful rebuild or a false reopening.** On
one outcome of chance `1` where the class reopens with no rebuild succeeding and no false reopening, the reopening's
chance `1` exceeds the sum of the two, `0`. -/
theorem reopen_needs_route :
    ¬ (∑ _ω : Unit, (1 : ℝ) * (if true then 1 else 0) ≤
      ∑ _ω : Unit, (1 : ℝ) * (if (false || false) then 1 else 0) + ∑ _ω : Unit, (1 : ℝ) * (if false then 1 else 0)) := by
  sorry

/-! ## Recognizability, sensitivity and observed rates -/

/-- **Control for `Veil.Studies.accuracy_le_tv`: the rule's weights must be at most `1`.** With `P = (1, 0)`,
`Q = (0, 1)` and the weight `c = (2, 0)`, the "accuracy" form gives `2·(3/2) − 1 = 2`, above the total variation `1`. -/
theorem accuracy_needs_c_le_one :
    ∃ (P Q c : Fin 2 → ℝ), ∑ ω, P ω = 1 ∧ ∑ ω, Q ω = 1 ∧ (∀ ω, 0 ≤ c ω) ∧ ¬ (∀ ω, c ω ≤ 1) ∧
      ¬ (2 * ((∑ ω, P ω * c ω + ∑ ω, Q ω * (1 - c ω)) / 2) - 1 ≤ (∑ ω, |P ω - Q ω|) / 2) := by
  sorry

/-- **Control for `Veil.StudiesB.true_rate_le`: the sensitivity must be at least its lower bound.** With a true rate
`t = 1`, a sensitivity `η = 1/2` below the bound `η_L = 1` and a detected rate `u = 1/2`, the true rate is not at most
`u/η_L = 1/2`. -/
theorem true_rate_needs_floor :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (1 / 2 : ℝ) * 1 ≤ 1 / 2 ∧ ¬ ((1 : ℝ) ≤ 1 / 2) ∧ ¬ ((1 : ℝ) ≤ (1 / 2) / 1) := by
  sorry

/-- **Control for `Veil.StudiesB.observed_interval`: the resolved incorrect count must be at most the unresolved
count.** With `y = 0`, `u = 1`, `N = 1` and `w = 2`, the rate `(y + w)/N = 2` is above `(y + u)/N = 1`. -/
theorem observed_needs_w_le_u : (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 2 ∧ ¬ ((2 : ℝ) ≤ 1) ∧ ¬ (((0 : ℝ) + 2) / 1 ≤ (0 + 1) / 1) := by
  sorry

/-! ## Trends and the continuum -/

/-- **Control for `Veil.StudiesB.exp_trend_summable`: the scale must be nonzero.** With `c = 0`, growth `2` and decline
`1`, the terms are all `0` and summable, though the growth exceeds the decline. -/
theorem summable_needs_c_ne_zero : ¬ (Summable (fun t : ℕ => (0 : ℝ) * (2 / 1) ^ t) ↔ (2 : ℝ) < 1) := by
  sorry

/-- **Control for `Veil.StudiesB.continuum_maximizer`: the worth must be at least `1`.** At `V = 0` the maximizer of
`(1 − x²)x` over `x ≥ 0` is `1/√3`, above `1/2`, outside the menu. -/
theorem maximizer_needs_V_ge_one : ¬ (contMax 0 ≤ 1 / 2) := by
  sorry

/-! ## The least plans are least, not less -/

/-- **Control for `Veil.Studies.study1_least`: the counts must be below `773` and `473`.** At `773` the plan "at most
`3` late" is valid at `5%` with power at least `99%`, and at `473` "at most `1`" with power at least `90%`. -/
theorem study1_least_tight :
    ¬ (∀ n < 774, ∀ k, binCdf n k (1 / 100) ≤ 1 / 20 → binCdf n k (1 / 1000) < 99 / 100) ∧
    ¬ (∀ n < 474, ∀ k, binCdf n k (1 / 100) ≤ 1 / 20 → binCdf n k (1 / 1000) < 9 / 10) := by
  sorry

/-- **Control for `Veil.StudiesB.study4_least`: the counts must be below `36`, `51` and `55`.** At those counts the
attempt plans (at most `2`, `3` and `3` nonqualifications) are valid at their levels with power at least `90%`. -/
theorem study4_least_tight :
    ¬ (∀ n < 37, ∀ k, binCdf n k (19 / 100) ≤ 1 / 40 → binCdf n k (298 / 10 ^ 4) < 9 / 10) ∧
    ¬ (∀ n < 52, ∀ k, binCdf n k (19 / 100) ≤ 1 / 120 → binCdf n k (298 / 10 ^ 4) < 9 / 10) ∧
    ¬ (∀ n < 56, ∀ k, binCdf n k (19 / 100) ≤ 1 / 240 → binCdf n k (298 / 10 ^ 4) < 9 / 10) := by
  sorry

/-- **Control for `Veil.Studies.study5_least`: the count must be below `725`.** At `725` the plan "at most `6`" is valid
at `1%` with power at least `90%` at `0.5%`. -/
theorem study5_least_tight :
    ¬ (∀ n < 726, ∀ k, binCdf n k (1 / 50) ≤ 1 / 100 → binCdf n k (1 / 200) < 9 / 10) := by
  sorry

/-- **Control for `Veil.Studies.study6_least`: the count must be below `156`.** At `156` the plan "at most `7`" is valid
at `1%` with power at least `90%` at `0.03`. -/
theorem study6_least_tight :
    ¬ (∀ n < 157, ∀ k, binCdf n k (1 / 10) ≤ 1 / 100 → binCdf n k (3 / 100) < 9 / 10) := by
  sorry

end Veil.StudiesControls
