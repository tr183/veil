/-
veil: release 55, negative controls for `Veil.Recovering` (Section 11). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/RecoveringControls.lean` repeats every statement word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.Recovering

/-!
# Veil.RecoveringControls: negative controls for `Veil.Recovering`

Each control shows that a premise of a theorem in `Veil.Recovering` is needed: every other premise holds on a concrete
case, and the conclusion fails.

1. The 0-or-1 law: `certain_needs_independence`, `round_total_not_enough`, `never_needs_same_law`,
   `mean_level_not_enough`.
2. Random recovery: `mean_balance_not_enough`, `random_never_needs_R_le_one`, `random_certain_needs_R_nonneg`,
   `random_certain_needs_W_nonneg`, `random_certain_needs_independence`.
3. The average work: `fading_not_enough`, `residue_needs_a_floor`, `finite_average_exceeds`,
   `average_needs_not_summable`, `average_limsup_needs_pos`.
4. Uniform recovery: `uniform_needs_a_le_one`, `full_recovery_often_not_enough`.
5. The level to hold: `level_to_hold_needs_continuity`, `level_to_hold_needs_monotone`, `level_to_hold_needs_c_nonneg`.
6. Work that falls: `necessary_needs_independence`, `sufficient_needs_integrable`, `sufficient_needs_every_past`,
   `sufficient_needs_slow_fall`.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology
open Veil.Recovering

namespace Veil.RecoveringControls

/-! ### Coins -/

/-- (definition) One coin: `true` with chance `p`. -/
noncomputable def coin (p : unitInterval) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- (helper) The coin's law is a probability measure. -/
instance coin_prob (p : unitInterval) : IsProbabilityMeasure (coin p) := by
  refine ⟨?_⟩
  simp only [coin, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add p.2.1 (by linarith [p.2.2])]
  simp

/-- (helper) The chance that the coin shows `true`. -/
theorem coin_true (p : unitInterval) : coin p {b | b = true} = ENNReal.ofReal p := by
  sorry

/-- (helper) The chance that the coin shows `false`. -/
theorem coin_false (p : unitInterval) : coin p {b | b = false} = ENNReal.ofReal (1 - p) := by
  sorry

/-- (helper) A mean over one coin. -/
theorem coin_integral (p : unitInterval) (f : Bool → ℝ) : ∫ ω, f ω ∂coin p = p * f true + (1 - p) * f false := by
  sorry

/-- (definition) Independent coins, one for each round, each `true` with chance `p`. -/
noncomputable def coins (p : unitInterval) : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coin p

/-- (helper) The law of the coins is a probability measure. -/
instance coins_prob (p : unitInterval) : IsProbabilityMeasure (coins p) := by
  unfold coins; infer_instance

/-- (helper) The coins are independent. -/
theorem coins_indep (p : unitInterval) : iIndepFun (fun (s : ℕ) (ω : ℕ → Bool) => ω s) (coins p) := by
  sorry

/-- (helper) Each round's coin has the law `coin p`. -/
theorem coins_map (p : unitInterval) (s : ℕ) : (coins p).map (fun ω => ω s) = coin p := by
  sorry

/-- (helper) The coins have one law. -/
theorem coins_ident (p : unitInterval) (s : ℕ) :
    IdentDistrib (fun ω : ℕ → Bool => ω s) (fun ω => ω 0) (coins p) (coins p) := by
  sorry

/-- (helper) The chance that round `s`'s coin shows `true`. -/
theorem coins_true (p : unitInterval) (s : ℕ) : coins p {ω | ω s = true} = ENNReal.ofReal p := by
  sorry

/-- (helper) The chance that round `s`'s coin shows `false`. -/
theorem coins_false (p : unitInterval) (s : ℕ) : coins p {ω | ω s = false} = ENNReal.ofReal (1 - p) := by
  sorry

/-- (helper) A value reached with a positive chance is at most the essential supremum. -/
theorem le_essSup_of_chance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ≥0∞} {a : ℝ≥0∞}
    (h : μ {ω | a ≤ f ω} ≠ 0) : a ≤ essSup f μ := by
  sorry

/-- (helper) When nothing is left after the round itself, the level is the round's own contribution. -/
theorem carriedLevel_own {Ω : Type*} (Y : ℕ → ℕ → Ω → ℝ≥0∞) (h : ∀ s k ω, Y s (k + 1) ω = 0) (t : ℕ) (ω : Ω) :
    carriedLevel Y t ω = Y t 0 ω := by
  sorry

/-- (helper) The half, as a chance. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- (helper) The half's value. -/
theorem half_val : ((half : unitInterval) : ℝ) = 1 / 2 := by
  sorry

/-! ### 1. The 0-or-1 law -/

/-- **`certain_exceeds` needs independence.** One coin serves all rounds, and a round adds `1` if it shows `true`. The
law is the same in every round and the worst cases sum to `1`, above `1/2`; yet the level ever passes `1/2` with chance
exactly `1/2`, and not for certain. -/
theorem certain_needs_independence :
    ∃ Y : ℕ → ℕ → Bool → ℝ≥0∞, (∀ s k, Measurable (Y s k)) ∧
      (∀ s k, IdentDistrib (Y s k) (Y 0 k) (coin half) (coin half)) ∧
      1 / 2 < ∑' k, essSup (Y 0 k) (coin half) ∧
      coin half {ω | ∃ t, 1 / 2 < carriedLevel Y t ω} = 1 / 2 := by
  sorry

/-- **A sure bound on each round's total is not enough.** The rounds are independent with one law, and what a round
adds over all its ages is exactly `1`: all of it at once, or all of it one round later, by a coin. Yet the level passes
`1` in infinitely many rounds, for certain. The worst cases must be summed age by age. -/
theorem round_total_not_enough :
    ∃ (μ : Measure (ℕ → Bool)) (Y : ℕ → ℕ → (ℕ → Bool) → ℝ≥0∞), (∀ s k, Measurable (Y s k)) ∧
      iIndepFun (fun s ω k => Y s k ω) μ ∧
      (∀ s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) μ μ) ∧
      (∀ s ω, ∑' k, Y s k ω = 1) ∧ ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, 1 < carriedLevel Y t ω := by
  sorry

/-- (helper) Constants are independent. -/
theorem indep_unit {β : Type*} [MeasurableSpace β] (c : ℕ → β) :
    iIndepFun (fun s (_ : Unit) => c s) (Measure.dirac ()) := by
  sorry

/-- **`never_exceeds` needs one law for all rounds.** Round `s` adds `s`, for certain, and nothing of it is left later.
The rounds are independent, and round `0`'s worst cases sum to `0`; yet the level in round `t` is `t`. -/
theorem never_needs_same_law :
    ∃ Y : ℕ → ℕ → Unit → ℝ≥0∞, iIndepFun (fun s ω k => Y s k ω) (Measure.dirac ()) ∧
      ∑' k, essSup (Y 0 k) (Measure.dirac ()) = 0 ∧ ∀ (t : ℕ) ω, carriedLevel Y t ω = t := by
  sorry

/-- **A bound on the mean level is not enough.** A round adds a lump of `2` with chance `p`, independently, and nothing
is left the round after. The mean level is `2 p` in every round, as small as one likes, and for every `p > 0` the level
passes `1` in infinitely many rounds, for certain. -/
theorem mean_level_not_enough (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∃ Y : ℕ → ℕ → (ℕ → Bool) → ℝ≥0∞, (∀ s k, Measurable (Y s k)) ∧
      iIndepFun (fun s ω k => Y s k ω) (coins p) ∧
      (∀ s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) (coins p) (coins p)) ∧
      (∀ t, ∫⁻ ω, carriedLevel Y t ω ∂coins p = 2 * ENNReal.ofReal p) ∧
      ∀ᵐ ω ∂coins p, ∃ᶠ t in atTop, 1 < carriedLevel Y t ω := by
  sorry

/-! ### 2. Random recovery -/

/-- (definition) The level that recovers a share `R t` in round `t` and takes `W t`. -/
def runLevel {Ω : Type*} (R W : ℕ → Ω → ℝ) (x0 : ℝ) : ℕ → Ω → ℝ
  | 0, _ => x0
  | t + 1, ω => (1 - R t ω) * runLevel R W x0 t ω + W t ω

/-- **A balance in the mean is not enough.** Half of the level recovers each round, and a round's work adds `1` or `0`
by a fair coin, so the mean addition is exactly half of the threshold `1`, what recovers there. Yet the level passes
`1` in infinitely many rounds, for certain. -/
theorem mean_balance_not_enough :
    ∃ W X : ℕ → (ℕ → Bool) → ℝ, (∀ t, Measurable (W t)) ∧ iIndepFun W (coins half) ∧
      (∀ t, IdentDistrib (W t) (W 0) (coins half) (coins half)) ∧ (∀ t ω, 0 ≤ W t ω) ∧
      (∀ t, ∫ ω, W t ω ∂coins half = 1 / 2 * 1) ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ t ω, X (t + 1) ω = (1 - 1 / 2) * X t ω + W t ω) ∧ ∀ᵐ ω ∂coins half, ∃ᶠ t in atTop, 1 < X t ω := by
  sorry

/-- **`random_recovery_never` needs a recovery of at most the whole level.** With `R = 2` and `W = 2` in every round,
`W ≤ R x` at the threshold `x = 1`; but the level goes from `0` to `2`. -/
theorem random_never_needs_R_le_one :
    ∃ X : ℕ → ℝ, X 0 = 0 ∧ (∀ t, X (t + 1) = (1 - 2) * X t + 2) ∧ (2 : ℝ) ≤ 2 * 1 ∧ 1 < X 1 := by
  sorry

/-- **`random_recovery_certain` needs `0 ≤ R`.** With `R = -1` and no work, `W ≤ R x` fails at `x = 1`; yet the level
starts at `0` and stays there. -/
theorem random_certain_needs_R_nonneg (X : ℕ → ℝ) (h0 : X 0 = 0) (hX : ∀ t, X (t + 1) = (1 - -1) * X t + 0) :
    ¬ (0 : ℝ) ≤ -1 * 1 ∧ ∀ t, X t ≤ 1 := by
  sorry

/-- **`random_recovery_certain` needs `0 ≤ W`.** Nothing recovers, and a round adds `1` with chance `1/3` or takes `1`
away with chance `2/3`, independently. The addition is above `0 = R x` with a positive chance; yet the level falls
without bound, almost surely, and so passes `0` in finitely many rounds only. -/
theorem random_certain_needs_W_nonneg (p : unitInterval) (hp : (p : ℝ) = 1 / 3) :
    ∃ W : ℕ → (ℕ → Bool) → ℝ, (∀ t, Measurable (W t)) ∧ iIndepFun W (coins p) ∧
      (∀ t, IdentDistrib (W t) (W 0) (coins p) (coins p)) ∧ 0 < coins p {ω | 0 < W 0 ω} ∧
      ∀ᵐ ω ∂coins p, Tendsto (fun t => ∑ s ∈ range t, W s ω) atTop atBot := by
  sorry

/-- **`random_recovery_certain` needs independence.** Nothing recovers, and one fair coin decides for all rounds whether
each adds `1` or nothing. The addition passes `R x = 0` with a positive chance; yet with chance `1/2` the level stays
at `0`, below the threshold `1/2`. -/
theorem random_certain_needs_independence :
    ∃ W X : ℕ → Bool → ℝ, (∀ t, IdentDistrib (W t) (W 0) (coin half) (coin half)) ∧ (∀ t ω, 0 ≤ W t ω) ∧
      0 < coin half {ω | 0 * (1 / 2) < W 0 ω} ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ t ω, X (t + 1) ω = (1 - 0) * X t ω + W t ω) ∧ coin half {ω | ∀ t, X t ω = 0} = 1 / 2 := by
  sorry

/-! ### 3. The average work -/

/-- **Fading is not enough for constant work.** With the residue `h k = 1 / (k + 1)` every dose fades to nothing; yet
every constant work `w > 0` passes the threshold `1`. -/
theorem fading_not_enough :
    Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) ∧
      ∀ w : ℝ, 0 < w → ∃ t : ℕ, 1 < ∑ s ∈ range (t + 1), 1 / (((t - s : ℕ) : ℝ) + 1) * w := by
  sorry

/-- (helper) The level of constant work `1/2` when half of each dose is left after each round. -/
theorem halving_level (t : ℕ) : ∑ s ∈ range (t + 1), (1 / 2 : ℝ) ^ (t - s) * (1 / 2) = 1 - (1 / 2) ^ (t + 1) := by
  sorry

/-- **`total_work_le_of_residue` needs a floor under the residue.** With `h k = 2^(-k)`, above `0` at every age, constant
work `1/2` keeps the level at most `1` in every round, and the total work has no bound. -/
theorem residue_needs_a_floor :
    (∀ k : ℕ, 0 < (1 / 2 : ℝ) ^ k) ∧ (∀ t : ℕ, ∑ s ∈ range (t + 1), (1 / 2 : ℝ) ^ (t - s) * (1 / 2) ≤ 1) ∧
      Tendsto (fun T : ℕ => ∑ _s ∈ range T, (1 / 2 : ℝ)) atTop atTop := by
  sorry

/-- **The average bound is a bound in the long run.** With `h k = 2^(-k)`, one unit of work in round `0` and none later
keeps the level at most `1`; at `T = 1` the average work is `1`, above `x / ∑ h = 1/2`. -/
theorem finite_average_exceeds :
    (∀ t : ℕ, ∑ s ∈ range (t + 1), (1 / 2 : ℝ) ^ (t - s) * (if s = 0 then 1 else 0) ≤ 1) ∧
      1 / ∑' k : ℕ, (1 / 2 : ℝ) ^ k < (∑ s ∈ range 1, if s = 0 then (1 : ℝ) else 0) / (1 : ℕ) := by
  sorry

/-- **`average_tendsto_zero` needs a sum that is not finite.** With `h k = 2^(-k)` and constant work `1/2`, the level is
at most `1` in every round, and the average work is `1/2` forever. -/
theorem average_needs_not_summable :
    Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) ∧
      (∀ t : ℕ, ∑ s ∈ range (t + 1), (1 / 2 : ℝ) ^ (t - s) * (1 / 2) ≤ 1) ∧
      ∀ T : ℕ, 0 < T → (∑ _s ∈ range T, (1 / 2 : ℝ)) / T = 1 / 2 := by
  sorry

/-- **`average_limsup_le` needs `0 < ∑ h`.** If nothing is left of any work, `h = 0`, any work keeps the level at `0`.
Here work is `1` in every round and the threshold is `0`: the average is `1`, and Lean's `x / ∑ h` is `0 / 0 = 0`. -/
theorem average_limsup_needs_pos :
    (∀ t : ℕ, ∑ _s ∈ range (t + 1), (0 : ℝ) * 1 ≤ 0) ∧ (0 : ℝ) / ∑' _k : ℕ, (0 : ℝ) = 0 ∧
      ∀ T : ℕ, 0 < T → (∑ _s ∈ range T, (1 : ℝ)) / T = 1 := by
  sorry

/-! ### 4. Uniform recovery -/

/-- **`level_le_of_uniform` needs shares of at most `1`.** Let nothing be left in even rounds, and `j` times the level in
an odd round `j`. Every window of two rounds then leaves `0`, so the bound with `N = 2` and `q = 1/2` would be `4`; yet
the level in round `t = 2 n + 1` is `t + 1`. -/
theorem uniform_needs_a_le_one :
    ∃ a S : ℕ → ℝ, (∀ j, 0 ≤ a j) ∧ S 0 = 1 ∧ (∀ t, S (t + 1) = 1 + a (t + 1) * S t) ∧
      (∀ s, ∏ j ∈ range 2, a (s + 1 + j) ≤ 1 / 2) ∧ ∀ n : ℕ, S (2 * n + 1) = 2 * n + 2 := by
  sorry

open Classical in
/-- **Full recovery again and again is not enough.** Let everything recover in the rounds that are powers of two, and
nothing in the others. The level returns to one dose infinitely often; yet before each such round `2^(n+1)` it has
reached `2^n`, so it has no bound. The gaps between good rounds must be bounded. -/
theorem full_recovery_often_not_enough :
    ∃ a S : ℕ → ℝ, (∀ j, a j = 0 ∨ a j = 1) ∧ (∀ n : ℕ, a (2 ^ n) = 0) ∧ S 0 = 1 ∧
      (∀ t, S (t + 1) = 1 + a (t + 1) * S t) ∧ ∀ n : ℕ, S (2 ^ (n + 1) - 1) = 2 ^ n := by
  sorry

/-! ### 5. The level to hold -/

/-- **`level_to_hold` needs continuity.** Let half the level recover below `1`, and nothing at `1`. Constant work `1/2`
from `0` gives the levels `1 - 2^(-t)`, below the threshold `1` forever, and no level up to `1` recovers `1/2`. -/
theorem level_to_hold_needs_continuity :
    ¬ ∀ (r : ℝ → ℝ) (x x0 c : ℝ) (X : ℕ → ℝ), (∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y) →
      MonotoneOn (fun y => y - r y) (Set.Icc 0 x) → x0 ∈ Set.Icc 0 x → 0 ≤ c → X 0 = x0 →
      (∀ t, X t ≤ x → X (t + 1) = X t - r (X t) + c) → ((∀ t, X t ≤ x) ↔ ∃ y ∈ Set.Icc x0 x, c ≤ r y) := by
  sorry

/-- **`level_to_hold` needs `y - r y` not to fall.** Let recovery be a narrow peak of height `3/4` at the level `3/4`.
Constant work `1/2` is recovered there; but from `0` the levels are `0`, `1/2`, `1`, and `3/2`: the level jumps over the
peak. -/
theorem level_to_hold_needs_monotone :
    ¬ ∀ (r : ℝ → ℝ) (x x0 c : ℝ) (X : ℕ → ℝ), ContinuousOn r (Set.Icc 0 x) →
      (∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y) → x0 ∈ Set.Icc 0 x → 0 ≤ c → X 0 = x0 →
      (∀ t, X t ≤ x → X (t + 1) = X t - r (X t) + c) → ((∀ t, X t ≤ x) ↔ ∃ y ∈ Set.Icc x0 x, c ≤ r y) := by
  sorry

/-- **`level_to_hold` needs work that is not negative.** Let nothing recover at levels from `0` up, and let the level
rise by `100` from any level below `0`. With `c = -1` the levels are `0`, `-1`, and `98`, past the threshold `1`, though
`r 0 = 0` is above `c`. -/
theorem level_to_hold_needs_c_nonneg :
    ¬ ∀ (r : ℝ → ℝ) (x x0 c : ℝ) (X : ℕ → ℝ), ContinuousOn r (Set.Icc 0 x) →
      (∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y) → MonotoneOn (fun y => y - r y) (Set.Icc 0 x) → x0 ∈ Set.Icc 0 x →
      X 0 = x0 → (∀ t, X t ≤ x → X (t + 1) = X t - r (X t) + c) →
      ((∀ t, X t ≤ x) ↔ ∃ y ∈ Set.Icc x0 x, c ≤ r y) := by
  sorry

/-! ### 6. Work that falls -/

/-- **`log_decline_necessary` needs independence.** One fair coin decides for all rounds whether each dose is `2` or `0`,
and work is `1` in every round. The chances that a dose passes the threshold `1` add to infinity; yet with chance `1/2`
nothing ever crosses. -/
theorem necessary_needs_independence :
    ∃ W : ℕ → Bool → ℝ, (∀ t, Measurable (W t)) ∧ (∀ t, IdentDistrib (W t) (W 0) (coin half) (coin half)) ∧
      ∑' _t : ℕ, coin half {ω | 1 / 1 < W 0 ω} = ∞ ∧ coin half {ω | ∀ t, 1 * W t ω ≤ 1} = 1 / 2 := by
  sorry

/-- (definition) The law on `ℕ` that gives `n` the chance `2^(-(n+1))`. -/
noncomputable def geo : Measure ℕ := Measure.sum fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n

/-- (helper) It is a probability measure. -/
instance geo_prob : IsProbabilityMeasure geo := by
  refine ⟨?_⟩
  rw [geo, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- (helper) The chance of more than `2` is `1/8`. -/
theorem geo_tail : geo.real {n : ℕ | (2 : ℝ) < n} = 1 / 8 := by
  sorry

/-- **`log_decline_sufficient` needs the exponential moment to exist.** The dose of every round is one draw `n`, with
chance `2^(-(n+1))`; `θ = ln 4`, `φ = 1`, nothing carries over, and work is `1` in every round. The moment `E[4^n]` is
infinite, and Lean's conditional mean of a function that is not integrable is `0`, so `hcond` holds and says nothing.
The chance of passing `2` in the first round is `1/8`; the bound would be `4^(-2) = 1/16`. -/
theorem sufficient_needs_integrable :
    ∃ (F : Filtration ℕ (inferInstance : MeasurableSpace ℕ)) (W X : ℕ → ℕ → ℝ),
      (∀ t, Measurable[F (t + 1)] (W t)) ∧ (∀ t ω, 0 ≤ W t ω) ∧
      (∀ t, geo[fun ω => Real.exp (Real.log 4 * W t ω) | F t] ≤ᵐ[geo] fun _ => 1) ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ t ω, X (t + 1) ω = 0 * X t ω + 1 * W t ω) ∧
      (1 : ℝ) ^ (1 / (1 - 0 / 1) : ℝ) * Real.exp (-(Real.log 4 * 2 / 1)) < geo.real {ω | 2 < X 1 ω} := by
  sorry

/-- **`log_decline_sufficient` needs the moment bound given every past.** One draw serves all rounds: the dose is `8`
with chance `1/256` and `0` otherwise. The mean of `2^W` is `511/256`, at most `φ = 2`, in every round; but not given
the first dose. Half of the level carries over and work is `1`. The level after two rounds is `12`, above `11`, with
chance `1/256`; the bound would be `2^2 · 2^(-11) = 1/512`. -/
theorem sufficient_needs_every_past (p : unitInterval) (hp : (p : ℝ) = 1 / 256) :
    ∃ W X : ℕ → Bool → ℝ, (∀ t ω, 0 ≤ W t ω) ∧
      (∀ t, Integrable (fun ω => Real.exp (Real.log 2 * W t ω)) (coin p)) ∧
      (∀ t, ∫ ω, Real.exp (Real.log 2 * W t ω) ∂coin p ≤ 2) ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ t ω, X (t + 1) ω = 1 / 2 * X t ω + 1 * W t ω) ∧
      (2 : ℝ) ^ (1 / (1 - 1 / 2 / 1) : ℝ) * Real.exp (-(Real.log 2 * 11 / 1)) < (coin p).real {ω | 11 < X 2 ω} := by
  sorry

/-- **`log_decline_sufficient` needs work that does not fall too fast.** Every dose is `1`, `θ = ln 2`, `φ = 2`, and half
of the level carries over; work is `1` in the first round and `1/100` later, so that `β = 1` breaks `β w_t ≤ w_{t+1}`.
The level after two rounds is `51/100`, above `x = 1/4`, for certain; the bound would be `2^2 · 2^(-25) < 1`. What the
first round left is not small beside the second round's work. -/
theorem sufficient_needs_slow_fall :
    ∃ w X : ℕ → ℝ, (∀ t, 0 < w t) ∧ X 0 = 0 ∧ (∀ t, X (t + 1) = 1 / 2 * X t + w t * 1) ∧
      Real.exp (Real.log 2 * 1) ≤ 2 ∧ ¬ (∀ t, 1 * w t ≤ w (t + 1)) ∧ 1 / 4 < X 2 ∧
      (2 : ℝ) ^ (1 / (1 - 1 / 2 / 1) : ℝ) * Real.exp (-(Real.log 2 * (1 / 4) / w 1)) < 1 := by
  sorry

end Veil.RecoveringControls
