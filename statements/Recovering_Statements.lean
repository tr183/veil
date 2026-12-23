/-
veil: release 55, harm that recovers: never or certain, the finite sum, uniform recovery, the level to hold, and work
that falls (Propositions 11.16 to 11.21). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/Recovering.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.Recovering: harm that recovers, when constant work can last and how much

Each round's work leaves something that fades with age. The questions are when a level that recovers stays at most a
threshold `x` forever, and how much work that allows. Version 5's numbers.

1. `never_or_certain` (Proposition 11.17(a) and (b)): with independent rounds of the same law, the level never passes
   `x`, almost surely, when the worst cases sum over the ages to at most `x`, and otherwise passes it for certain
   (`chance_ever_exceeds`: 0 or 1).
2. `random_recovery_iff` (Proposition 11.21): the same when the rate of recovery is itself random.
3. `average_bound` and its corollaries (Proposition 11.18): the long-run average work is at most `x / ∑ h`, attained by
   constant work; it is zero when the shares left do not sum to a finite number; with a residue the total work is
   bounded.
4. `bounded_iff_uniform` (Proposition 11.19): the level is bounded exactly when recovery is uniform over windows;
   `slow_return`: every dose returns to zero and the level grows without bound.
5. `level_to_hold` (Proposition 11.20): with recovery that depends on the level, constant work is held forever exactly
   when some level between the start and the threshold recovers it.
6. `price_of_constant_work`, `never_or_certain_mixture` (Proposition 11.17(c)): when the law is not known, the chance of
   ever passing `x` is the chance that the law is one of the bad ones.
7. `log_decline_necessary`, `log_decline_sufficient`, `log_decline_memoryless` (Proposition 11.16): with unbounded
   doses work must fall. Work that falls like one over the logarithm of time is enough when the doses have an
   exponential moment, and meets any tolerance (`log_schedule_any_tolerance`). For exponential doses it is the exact
   order: here when nothing carries over, and in `Veil.RecoveringIII.exact_order` when the level does.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace Veil.Recovering

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. Never or certain -/

/-- (helper) **Runs come back.** Independent events, one for each round, each of chance at least `p > 0`: almost
surely, for infinitely many `j`, all `n` events of the block of rounds `j n, …, j n + n − 1` occur. The blocks are
disjoint, so their events are independent of chance at least `p ^ n`, and the second Borel–Cantelli lemma applies. -/
theorem run_io (B : ℕ → Set Ω) (hB : ∀ s, MeasurableSet (B s)) (hind : iIndepSet B μ) (n : ℕ)
    (p : ℝ≥0∞) (hp : p ≠ 0) (hpB : ∀ s, p ≤ μ (B s)) :
    ∀ᵐ ω ∂μ, ∃ᶠ j in atTop, ∀ i < n, ω ∈ B (j * n + i) := by
  sorry

/-- (helper) If `x` is below a finite sum of ceilings `m k`, it is below the sum of some levels `c k`, each zero or
strictly below its ceiling. -/
theorem exists_lower_levels (m : ℕ → ℝ≥0∞) (n : ℕ) :
    ∀ x : ℝ≥0∞, x < ∑ k ∈ range n, m k →
      ∃ c : ℕ → ℝ≥0∞, (∀ k < n, c k = 0 ∨ c k < m k) ∧ x < ∑ k ∈ range n, c k := by
  sorry

/-- The level after round `t`: `Y s k` is what round `s`'s work still contributes `k` rounds later, so the level is
`∑ k ≤ t, Y (t − k) k`. -/
noncomputable def carriedLevel (Y : ℕ → ℕ → Ω → ℝ≥0∞) (t : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ range (t + 1), Y (t - k) k ω

/-- (helper) The level is measurable. -/
theorem measurable_level (Y : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ s k, Measurable (Y s k)) (t : ℕ) :
    Measurable (carriedLevel Y t) := by
  sorry

/-- **Never (Proposition 11.17(a)).** If the most each round's work can still contribute at each age, its essential
supremum, sums over all ages to at most `x`, then almost surely the level is at most `x` in every round. The rounds
need not be independent: only that each `Y s k` has the law of `Y 0 k`. -/
theorem never_exceeds (Y : ℕ → ℕ → Ω → ℝ≥0∞)
    (hid : ∀ s k, IdentDistrib (Y s k) (Y 0 k) μ μ) (x : ℝ≥0∞)
    (hx : ∑' k, essSup (Y 0 k) μ ≤ x) : ∀ᵐ ω ∂μ, ∀ t, carriedLevel Y t ω ≤ x := by
  sorry

/-- **Certain (Proposition 11.17(b)).** If the essential suprema sum over all ages to more than `x`, and the rounds are
independent with the same law, then almost surely the level passes `x`, and does so in infinitely many rounds. Within a
round, what is left at different ages may depend on each other in any way. -/
theorem certain_exceeds (Y : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ s k, Measurable (Y s k))
    (hind : iIndepFun (fun s ω k => Y s k ω) μ)
    (hid : ∀ s k, IdentDistrib (Y s k) (Y 0 k) μ μ) (x : ℝ≥0∞)
    (hx : x < ∑' k, essSup (Y 0 k) μ) : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < carriedLevel Y t ω := by
  sorry

/-- **Never or certain (Proposition 11.17(a) and (b)).** The rounds' works are independent and have the same law; `Y s
k` is what round `s`'s work still contributes `k` rounds later, and `m k = essSup (Y 0 k)` is the most it can be. If `∑
m k ≤ x`, almost surely the level never passes `x`. If `∑ m k > x`, almost surely it passes `x` in infinitely many
rounds. There is no case between: constant work that nothing refuses is safe forever or fails for certain, and which of
the two depends only on the worst cases at each age, added up over the ages, and not on their chances. -/
theorem never_or_certain (Y : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ s k, Measurable (Y s k))
    (hind : iIndepFun (fun s ω k => Y s k ω) μ)
    (hid : ∀ s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) μ μ) (x : ℝ≥0∞) :
    (∑' k, essSup (Y 0 k) μ ≤ x → ∀ᵐ ω ∂μ, ∀ t, carriedLevel Y t ω ≤ x) ∧
    (x < ∑' k, essSup (Y 0 k) μ → ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < carriedLevel Y t ω) := by
  sorry

open Classical in
/-- **The chance of ever passing the threshold is 0 or 1**: it is 1 when the worst cases sum to more than `x`, and 0
otherwise. -/
theorem chance_ever_exceeds (Y : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ s k, Measurable (Y s k))
    (hind : iIndepFun (fun s ω k => Y s k ω) μ)
    (hid : ∀ s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) μ μ) (x : ℝ≥0∞) :
    μ {ω | ∃ t, x < carriedLevel Y t ω} = if x < ∑' k, essSup (Y 0 k) μ then 1 else 0 := by
  sorry

/-! ### 2. Random recovery -/

/-- **Never, with random recovery.** Each round a share `R t` of the level goes and `W t` is added, the pairs having
the same law. If almost surely a round's work is at most what recovery takes from the threshold, `W ≤ R · x`, then
almost surely the level is at most `x` forever. This half needs no independence, and no sign of `R`, `W` or `x`. -/
theorem random_recovery_never (R W : ℕ → Ω → ℝ) (X : ℕ → Ω → ℝ) (x x0 : ℝ)
    (hid : ∀ t, IdentDistrib (fun ω => (R t ω, W t ω)) (fun ω => (R 0 ω, W 0 ω)) μ μ)
    (hR : ∀ᵐ ω ∂μ, R 0 ω ≤ 1) (hx0 : x0 ≤ x) (hX0 : ∀ ω, X 0 ω = x0)
    (hX : ∀ t ω, X (t + 1) ω = (1 - R t ω) * X t ω + W t ω)
    (hle : ∀ᵐ ω ∂μ, W 0 ω ≤ R 0 ω * x) : ∀ᵐ ω ∂μ, ∀ t, X t ω ≤ x := by
  sorry

/-- **Certain, with random recovery.** If the pairs are independent with the same law, `0 ≤ R ≤ 1`, `0 ≤ W`, and
`W ≤ R · x` fails with positive chance, then almost surely the level passes `x` in infinitely many rounds, from any
nonnegative start. -/
theorem random_recovery_certain (R W : ℕ → Ω → ℝ) (X : ℕ → Ω → ℝ) (x x0 : ℝ)
    (hRm : ∀ t, Measurable (R t)) (hWm : ∀ t, Measurable (W t))
    (hind : iIndepFun (fun t ω => (R t ω, W t ω)) μ)
    (hid : ∀ t, IdentDistrib (fun ω => (R t ω, W t ω)) (fun ω => (R 0 ω, W 0 ω)) μ μ)
    (hR : ∀ᵐ ω ∂μ, 0 ≤ R 0 ω ∧ R 0 ω ≤ 1) (hW : ∀ᵐ ω ∂μ, 0 ≤ W 0 ω)
    (hx0 : 0 ≤ x0) (hX0 : ∀ ω, X 0 ω = x0)
    (hX : ∀ t ω, X (t + 1) ω = (1 - R t ω) * X t ω + W t ω)
    (hnot : ¬ ∀ᵐ ω ∂μ, W 0 ω ≤ R 0 ω * x) : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  sorry

/-- **Random recovery: never or certain (Proposition 11.21).** Independent pairs `(R t, W t)` with the same law, `0 ≤ R
≤ 1`, `0 ≤ W`, start `x0 ∈ [0, x]`, and `X (t + 1) = (1 − R t) · X t + W t`. If `W ≤ R · x` almost surely, the level is
at most `x` forever, almost surely; otherwise it passes `x` in infinitely many rounds, almost surely. So it stays below
forever exactly when no round, whatever its luck, adds more than its recovery takes from the threshold. -/
theorem random_recovery_iff (R W : ℕ → Ω → ℝ) (X : ℕ → Ω → ℝ) (x x0 : ℝ)
    (hRm : ∀ t, Measurable (R t)) (hWm : ∀ t, Measurable (W t))
    (hind : iIndepFun (fun t ω => (R t ω, W t ω)) μ)
    (hid : ∀ t, IdentDistrib (fun ω => (R t ω, W t ω)) (fun ω => (R 0 ω, W 0 ω)) μ μ)
    (hR : ∀ᵐ ω ∂μ, 0 ≤ R 0 ω ∧ R 0 ω ≤ 1) (hW : ∀ᵐ ω ∂μ, 0 ≤ W 0 ω)
    (hx0 : 0 ≤ x0) (hx0x : x0 ≤ x) (hX0 : ∀ ω, X 0 ω = x0)
    (hX : ∀ t ω, X (t + 1) ω = (1 - R t ω) * X t ω + W t ω) :
    ((∀ᵐ ω ∂μ, W 0 ω ≤ R 0 ω * x) → ∀ᵐ ω ∂μ, ∀ t, X t ω ≤ x) ∧
    ((¬ ∀ᵐ ω ∂μ, W 0 ω ≤ R 0 ω * x) → ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω) ∧
    ((∀ᵐ ω ∂μ, ∀ t, X t ω ≤ x) ↔ ∀ᵐ ω ∂μ, W 0 ω ≤ R 0 ω * x) := by
  sorry

/-! ### 3. The average work a level allows -/

/-- **The average bound (Proposition 11.18).** `h k` is the share of a round's work left `k` rounds later, `w s ≥ 0`
the work of round `s`, and the level `∑ s ≤ t, h (t − s) · w s` is at most `x` after every round. Then the sum of the
shares over ages `0, …, m` times the work of the first `T − m` rounds is at most `T · x`. -/
theorem average_bound (h w : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hw : ∀ s, 0 ≤ w s)
    (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) (m T : ℕ) :
    (∑ k ∈ range (m + 1), h k) * (∑ s ∈ range (T - m), w s) ≤ T * x := by
  sorry

/-- (helper) The threshold of a constraint that is met is nonnegative. -/
theorem threshold_nonneg (h w : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hw : ∀ s, 0 ≤ w s)
    (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) : 0 ≤ x := by
  sorry

/-- **A residue bounds the total work (Proposition 11.18(a)).** If at least a share `c > 0` of every round's work is
never recovered, then all the work ever done is at most `x / c`. -/
theorem total_work_le_of_residue (h w : ℕ → ℝ) (x c : ℝ) (hc : 0 < c) (hh : ∀ k, c ≤ h k)
    (hw : ∀ s, 0 ≤ w s) (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) (T : ℕ) :
    ∑ s ∈ range T, w s ≤ x / c := by
  sorry

/-- (helper) The average work over `T` rounds is at most `(1 + m / T) · x / ∑ k ≤ m, h k`. -/
theorem average_le (h w : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hw : ∀ s, 0 ≤ w s)
    (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) (m T : ℕ)
    (hm : 0 < ∑ k ∈ range (m + 1), h k) (hT : 0 < T) :
    (∑ s ∈ range T, w s) / T ≤ (1 + m / T) * (x / ∑ k ∈ range (m + 1), h k) := by
  sorry

/-- (helper) The average work is in the end at most any number above `x / ∑ k ≤ m, h k`. -/
theorem eventually_average_le (h w : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hw : ∀ s, 0 ≤ w s)
    (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) (m : ℕ)
    (hm : 0 < ∑ k ∈ range (m + 1), h k) (b : ℝ) (hb : x / ∑ k ∈ range (m + 1), h k < b) :
    ∀ᶠ T : ℕ in atTop, (∑ s ∈ range T, w s) / T ≤ b := by
  sorry

/-- **No finite sum, no lasting work (Proposition 11.18(b)).** If the shares left do not sum to a finite number, then
under any rule that keeps the level at most `x` the average work per round goes to zero, even if every single dose is
recovered in full in the end. -/
theorem average_tendsto_zero (h w : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hw : ∀ s, 0 ≤ w s)
    (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) (hns : ¬ Summable h) :
    Tendsto (fun T : ℕ => (∑ s ∈ range T, w s) / T) atTop (𝓝 0) := by
  sorry

/-- **The long-run average work (Proposition 11.18(c)).** If the shares left sum to `H > 0`, then under any rule that
keeps the level at most `x` the average work per round is in the end at most any number above `x / H`, and its limit
superior is at most `x / H`. -/
theorem average_limsup_le (h w : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hw : ∀ s, 0 ≤ w s)
    (hx : ∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) (hs : Summable h)
    (hH : 0 < ∑' k, h k) :
    (∀ b, x / (∑' k, h k) < b → ∀ᶠ T : ℕ in atTop, (∑ s ∈ range T, w s) / T ≤ b) ∧
    limsup (fun T : ℕ => (∑ s ∈ range T, w s) / T) atTop ≤ x / ∑' k, h k := by
  sorry

/-- **Constant work attains the bound (Proposition 11.18(c)).** The constant work `x / H` keeps the level at most `x`
after every round, and its average is `x / H`: the bound of `average_limsup_le` is the best. -/
theorem constant_work_attains (h : ℕ → ℝ) (x : ℝ) (hh : ∀ k, 0 ≤ h k) (hx0 : 0 ≤ x)
    (hs : Summable h) (hH : 0 < ∑' k, h k) :
    (∀ t : ℕ, ∑ s ∈ range (t + 1), h (t - s) * (x / ∑' k, h k) ≤ x) ∧
    ∀ T : ℕ, 0 < T → (∑ _s ∈ range T, x / ∑' k, h k) / T = x / ∑' k, h k := by
  sorry

/-! ### 4. Bounded levels and uniform recovery -/

/-- (helper) The level is at least one round's dose. -/
theorem one_le_level (a S : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (hS0 : S 0 = 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) : ∀ t, 1 ≤ S t := by
  sorry

/-- The recursion is the level of unit work: `S t = ∑ s ≤ t, ∏ (s < j ≤ t), a j`, where the product is the share of
round `s`'s dose left after round `t`. -/
theorem level_eq_sum (a S : ℕ → ℝ) (hS0 : S 0 = 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) :
    ∀ t, S t = ∑ s ∈ range (t + 1), ∏ j ∈ Ioc s t, a j := by
  sorry

/-- (helper) If the level is at most `G`, the share left after any `n` rounds is at most `G · (1 − 1 / G) ^ n`. -/
theorem window_le_geometric (a S : ℕ → ℝ) (G : ℝ) (ha0 : ∀ j, 0 ≤ a j) (hS0 : S 0 = 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) (hG : ∀ t, S t ≤ G) (s n : ℕ) :
    ∏ j ∈ range n, a (s + 1 + j) ≤ G * (1 - 1 / G) ^ n := by
  sorry

/-- (helper) The level `n` rounds later is at most `n` new doses and the share left of the level now. -/
theorem level_window (a S : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) (t n : ℕ) :
    S (t + n) ≤ n + (∏ j ∈ range n, a (t + 1 + j)) * S t := by
  sorry

/-- **Uniform recovery bounds the level (Proposition 11.19).** If over every window of `N` rounds at most a share `q <
1` is left, the level of unit work is at most `N / (1 − q)` forever. -/
theorem level_le_of_uniform (a S : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hS0 : S 0 = 1) (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) (N : ℕ) (hN : 1 ≤ N) (q : ℝ)
    (hq : q < 1) (hw : ∀ s, ∏ j ∈ range N, a (s + 1 + j) ≤ q) :
    ∀ t, S t ≤ N / (1 - q) := by
  sorry

/-- **The level is bounded exactly when recovery is uniform (Proposition 11.19).** Round `j` leaves a share `a j ∈ [0,
1]` of the level and adds one dose. The level is bounded forever if and only if there are a length `N ≥ 1` and a share
`q < 1` such that every window of `N` consecutive rounds leaves at most `q`. -/
theorem bounded_iff_uniform (a S : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hS0 : S 0 = 1) (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) :
    BddAbove (Set.range S) ↔
      ∃ N : ℕ, 1 ≤ N ∧ ∃ q : ℝ, q < 1 ∧ ∀ s, ∏ j ∈ range N, a (s + j) ≤ q := by
  sorry

/-- **Every dose returns to zero and the level still grows without bound (after Proposition 11.19).** With `a j = 1 − 1
/ (j + 1)`, every round recovers something, every single dose goes to zero, and the level of unit work is `(t + 2) /
2`. -/
theorem slow_return (a S : ℕ → ℝ) (haj : ∀ j : ℕ, a j = 1 - 1 / ((j : ℝ) + 1)) (hS0 : S 0 = 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) :
    (∀ j, 0 ≤ a j ∧ a j < 1) ∧
    (∀ s, Tendsto (fun n => ∏ j ∈ range n, a (s + 1 + j)) atTop (𝓝 0)) ∧
    (∀ t : ℕ, S t = ((t : ℝ) + 2) / 2) ∧ ¬ BddAbove (Set.range S) := by
  sorry

/-! ### 5. The level to hold -/

/-- **Constant work is held forever exactly when some level recovers it (Proposition 11.20).** At level `y` a round
recovers `r y`, with `0 ≤ r y ≤ y`, `r` continuous, and what is left, `y − r y`, not falling in `y`. From `x0 ∈ [0, x]`
with constant work `c ≥ 0`, the level stays at most `x` forever if and only if some level `y` between `x0` and `x`
recovers at least `c` in a round. The recursion is asked only while the level is at most `x`, so `r` outside `[0, x]`
does not matter. -/
theorem level_to_hold (r : ℝ → ℝ) (x x0 c : ℝ) (X : ℕ → ℝ)
    (hcont : ContinuousOn r (Set.Icc 0 x)) (hr : ∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y)
    (hmono : MonotoneOn (fun y => y - r y) (Set.Icc 0 x)) (hx0 : x0 ∈ Set.Icc 0 x)
    (hc : 0 ≤ c) (hX0 : X 0 = x0) (hX : ∀ t, X t ≤ x → X (t + 1) = X t - r (X t) + c) :
    (∀ t, X t ≤ x) ↔ ∃ y ∈ Set.Icc x0 x, c ≤ r y := by
  sorry

/-- **The best constant work and the level to hold it at (Proposition 11.20).** There is a level `y` between `x0` and
`x` at which recovery is greatest, and a constant work `c` is held forever from `x0` exactly when `c ≤ r y`. -/
theorem best_constant_work (r : ℝ → ℝ) (x x0 : ℝ)
    (hcont : ContinuousOn r (Set.Icc 0 x)) (hr : ∀ y ∈ Set.Icc 0 x, 0 ≤ r y ∧ r y ≤ y)
    (hmono : MonotoneOn (fun y => y - r y) (Set.Icc 0 x)) (hx0 : x0 ∈ Set.Icc 0 x) :
    ∃ y ∈ Set.Icc x0 x, (∀ z ∈ Set.Icc x0 x, r z ≤ r y) ∧
      ∀ (c : ℝ) (X : ℕ → ℝ), 0 ≤ c → X 0 = x0 →
        (∀ t, X t ≤ x → X (t + 1) = X t - r (X t) + c) → ((∀ t, X t ≤ x) ↔ c ≤ r y) := by
  sorry

/-! ### 6. The price of constant work -/

/-- **The price of constant work.** `Θ` is what is not known about the law. The premise `hcond` is the 0-or-1 law
itself: given `Θ`, the event `A` (the level ever passes the threshold) is certain when `Θ ∈ B` and impossible
otherwise. Then its chance is exactly the chance that `Θ ∈ B`. That constant work meets the premise is
`never_or_certain`; `never_or_certain_mixture` puts the two together. -/
theorem price_of_constant_work {E : Type*} [MeasurableSpace E] [IsFiniteMeasure μ] (Θ : Ω → E)
    (hΘ : Measurable Θ) (A : Set Ω) (hA : MeasurableSet A) (B : Set E) (hB : MeasurableSet B)
    (hcond : μ[A.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap Θ inferInstance]
      =ᵐ[μ] (Θ ⁻¹' B).indicator fun _ => 1) :
    μ A = μ (Θ ⁻¹' B) := by
  sorry

/-- (helper) The essential supremum is a measurable function of the law. -/
theorem measurable_essSup_kernel {E : Type*} [MeasurableSpace E] (κ : Kernel E Ω)
    (f : Ω → ℝ≥0∞) (hf : Measurable f) : Measurable fun θ => essSup f (κ θ) := by
  sorry

/-- **Never or certain, when the law is not known (Proposition 11.17(c)).** `ν` is the distribution of the unknown `θ`,
and given `θ` the rounds are independent with the same law. Then the chance of ever passing `x` is exactly the
`ν`-chance that the worst cases of the true law sum to more than `x`. The mixture may be finite, countable or
continuous. -/
theorem never_or_certain_mixture {E : Type*} [MeasurableSpace E] (ν : Measure E) (κ : Kernel E Ω)
    (Y : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ s k, Measurable (Y s k))
    (hind : ∀ᵐ θ ∂ν, iIndepFun (fun s ω k => Y s k ω) (κ θ))
    (hid : ∀ᵐ θ ∂ν, ∀ s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) (κ θ) (κ θ))
    (x : ℝ≥0∞) :
    (ν.bind κ) {ω | ∃ t, x < carriedLevel Y t ω} = ν {θ | x < ∑' k, essSup (Y 0 k) (κ θ)} := by
  sorry

open Classical in
/-- **The same for finitely or countably many laws** `P i` with weights `p i`: the chance of ever passing `x` is the
total weight of the laws whose worst cases sum to more than `x`. -/
theorem never_or_certain_countable {ι : Type*} [Countable ι] (p : ι → ℝ≥0∞) (P : ι → Measure Ω)
    (Y : ℕ → ℕ → Ω → ℝ≥0∞) (hm : ∀ s k, Measurable (Y s k))
    (hind : ∀ i, iIndepFun (fun s ω k => Y s k ω) (P i))
    (hid : ∀ i s, IdentDistrib (fun ω k => Y s k ω) (fun ω k => Y 0 k ω) (P i) (P i))
    (x : ℝ≥0∞) :
    (Measure.sum fun i => p i • P i) {ω | ∃ t, x < carriedLevel Y t ω}
      = ∑' i, if x < ∑' k, essSup (Y 0 k) (P i) then p i else 0 := by
  sorry

/-! ### 7. Work that declines like one over the logarithm of time -/

/-- (helper) Independent doses `W t`, not necessarily of the same law, at works `w t`: if the chances that a single
round's dose alone passes `x` sum to infinity, the level passes `x` in infinitely many rounds, almost surely. -/
theorem exceeds_of_tsum_eq_top (w : ℕ → ℝ) (W X : ℕ → Ω → ℝ) (x : ℝ) (hw : ∀ t, 0 < w t)
    (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W μ)
    (hXW : ∀ t, ∀ᵐ ω ∂μ, w t * W t ω ≤ X t ω)
    (hsum : ∑' t, μ {ω | x / w t < W t ω} = ∞) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  sorry

/-- **How fast work must fall (Proposition 11.16(b)).** The doses are independent with the same law, round `t` does
work `w t > 0`, and the level is at least the round's own dose, `w t · W t`. If the chances `P(W > x / w t)` sum to
infinity, then almost surely the level passes `x` in infinitely many rounds. -/
theorem log_decline_necessary (w : ℕ → ℝ) (W X : ℕ → Ω → ℝ) (x : ℝ) (hw : ∀ t, 0 < w t)
    (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W μ)
    (hid : ∀ t, IdentDistrib (W t) (W 0) μ μ)
    (hXW : ∀ t, ∀ᵐ ω ∂μ, w t * W t ω ≤ X t ω)
    (hsum : ∑' t, μ {ω | x / w t < W 0 ω} = ∞) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  sorry

/-- (helper) If `U` has mean at most `C` on every event of the past, then `E[G · U] ≤ C · E[G]` for every nonnegative
`G` fixed by the past. -/
theorem lintegral_mul_le_of_past {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (hm : m ≤ mΩ) (U : Ω → ℝ≥0∞)
    (hU : Measurable U) (C : ℝ≥0∞)
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, U ω ∂μ ≤ C * μ A) (G : Ω → ℝ≥0∞)
    (hG : Measurable[m] G) : ∫⁻ ω, G ω * U ω ∂μ ≤ C * ∫⁻ ω, G ω ∂μ := by
  sorry

/-- (helper) The chord of the exponential: `exp (l y) ≤ φ ^ l · ((1 − l) + l · exp y / φ)` for `l ∈ [0, 1]`. -/
theorem exp_mul_le (φ l y : ℝ) (hφ : 1 ≤ φ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    Real.exp (l * y) ≤ φ ^ l * (1 - l) + φ ^ l * (l / φ) * Real.exp y := by
  sorry

/-- (helper) If `E[exp (θ V) | past] ≤ φ` then for `l ∈ [0, 1]` and `G ≥ 0` fixed by the past,
`E[G · exp (l θ V)] ≤ φ ^ l · E[G]` (Jensen's inequality, conditionally). -/
theorem lintegral_tilt_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (V : Ω → ℝ) (hV : Measurable V) (θ φ l : ℝ) (hφ : 1 ≤ φ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hint : Integrable (fun ω => Real.exp (θ * V ω)) μ)
    (hcond : μ[fun ω => Real.exp (θ * V ω) | m] ≤ᵐ[μ] fun _ => φ) (G : Ω → ℝ≥0∞)
    (hG : Measurable[m] G) :
    ∫⁻ ω, G ω * ENNReal.ofReal (Real.exp (l * (θ * V ω))) ∂μ
      ≤ ENNReal.ofReal (φ ^ l) * ∫⁻ ω, G ω ∂μ := by
  sorry

/-- **How fast is enough, one round (Proposition 11.16(a)).** Each round leaves a share `r0` of the level and adds `w t
· W t`, `W t ≥ 0`. The doses may depend on the past, with `E[exp (θ W t) | past] ≤ φ`, and the work falls no faster
than by `β` a round, `r0 < β`. Then the chance that the level after round `t` passes `x` is at most `φ ^ (1 / (1 − r0 /
β)) · exp (−θ x / w t)`. Integrability of `exp (θ W t)` is asked because Mathlib's conditional expectation of a
function that is not integrable is zero, so without it the bound on the conditional mean would say nothing. -/
theorem log_decline_sufficient [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ)
    (W X : ℕ → Ω → ℝ) (x r0 β θ φ : ℝ) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hrβ : r0 < β)
    (hθ : 0 < θ) (hφ : 1 ≤ φ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hW0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω)
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, μ[fun ω => Real.exp (θ * W t ω) | F t] ≤ᵐ[μ] fun _ => φ)
    (hX0 : ∀ ω, X 0 ω = 0) (hX : ∀ t ω, X (t + 1) ω = r0 * X t ω + w t * W t ω)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    μ.real {ω | x < X (t + 1) ω} ≤ φ ^ (1 / (1 - r0 / β)) * Real.exp (-(θ * x / w t)) := by
  sorry

/-- **How fast is enough, forever.** Under the premises of `log_decline_sufficient`, the chance of ever passing
`x ≥ 0` is at most the sum of the rounds' bounds. -/
theorem log_decline_forever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ)
    (W X : ℕ → Ω → ℝ) (x r0 β θ φ : ℝ) (hx : 0 ≤ x) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0)
    (hrβ : r0 < β) (hθ : 0 < θ) (hφ : 1 ≤ φ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hW0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω)
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, μ[fun ω => Real.exp (θ * W t ω) | F t] ≤ᵐ[μ] fun _ => φ)
    (hX0 : ∀ ω, X 0 ω = 0) (hX : ∀ t ω, X (t + 1) ω = r0 * X t ω + w t * W t ω)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) :
    μ {ω | ∃ t, x < X t ω}
      ≤ ∑' t, ENNReal.ofReal (φ ^ (1 / (1 - r0 / β)) * Real.exp (-(θ * x / w t))) := by
  sorry

/-- (helper) The work `c / log (t + n)` falls no faster than by `β` a round as soon as `β · log (n + 1) ≤ log n`. -/
theorem log_schedule_ratio (n : ℕ) (hn : 2 ≤ n) (β c : ℝ) (hc : 0 < c)
    (hβ : β * Real.log (n + 1) ≤ Real.log n) (t : ℕ) :
    β * (c / Real.log ((t : ℝ) + n)) ≤ c / Real.log (((t + 1 : ℕ) : ℝ) + n) := by
  sorry

/-- **The logarithmic schedule is enough.** With work `c / log (t + n)`, `n ≥ 2` large enough that `β · log (n + 1) ≤
log n`, the chance of ever passing `x` is at most a constant times `∑ t, (t + n) ^ (−θ x / c)`. The theorem does not
say when that sum is finite: it is exactly when `c < θ x`, by `Veil.RecoveringIII.charge_finite_iff`. -/
theorem log_schedule_forever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (n : ℕ) (hn : 2 ≤ n)
    (W X : ℕ → Ω → ℝ) (x r0 β θ φ c : ℝ) (hx : 0 ≤ x) (hc : 0 < c) (hr0 : 0 ≤ r0)
    (hrβ : r0 < β) (hθ : 0 < θ) (hφ : 1 ≤ φ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hW0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω)
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, μ[fun ω => Real.exp (θ * W t ω) | F t] ≤ᵐ[μ] fun _ => φ)
    (hX0 : ∀ ω, X 0 ω = 0)
    (hX : ∀ (t : ℕ) ω, X (t + 1) ω = r0 * X t ω + c / Real.log ((t : ℝ) + n) * W t ω)
    (hβ : β * Real.log (n + 1) ≤ Real.log n) :
    μ {ω | ∃ t, x < X t ω}
      ≤ ENNReal.ofReal (φ ^ (1 / (1 - r0 / β)))
        * ∑' t : ℕ, ENNReal.ofReal (((t : ℝ) + n) ^ (-(θ * x / c))) := by
  sorry

/-- **Any tolerance is met (Proposition 11.16(c)).** If the level fades, `r0 < 1`, and `c < θ x`, then for every
tolerance `ε > 0` there is a start `N`, fixed by the numbers alone, such that with work `c / log (t + n)`, `n ≥ N`, the
chance of ever passing `x` is at most `ε`, for every process of doses with `E[exp (θ W t) | past] ≤ φ`. -/
theorem log_schedule_any_tolerance (x r0 θ φ c : ℝ) (ε : ℝ≥0∞) (hε : ε ≠ 0) (hc : 0 < c)
    (hr0 : 0 ≤ r0) (hr1 : r0 < 1) (hθ : 0 < θ) (hφ : 1 ≤ φ) (hcx : c < θ * x) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (Ω : Type*) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ),
        (∀ t, Measurable[F (t + 1)] (W t)) → (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) →
        (∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ) →
        (∀ t, μ[fun ω => Real.exp (θ * W t ω) | F t] ≤ᵐ[μ] fun _ => φ) →
        (∀ ω, X 0 ω = 0) →
        (∀ (t : ℕ) ω, X (t + 1) ω = r0 * X t ω + c / Real.log ((t : ℝ) + n) * W t ω) →
        μ {ω | ∃ t, x < X t ω} ≤ ε := by
  sorry

/-- **The total work is unbounded** under the logarithmic schedule, though each round's work falls to zero. -/
theorem log_schedule_total_work (n : ℕ) (hn : 2 ≤ n) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun T => ∑ t ∈ range T, c / Real.log ((t : ℝ) + n)) atTop atTop := by
  sorry

/-- (helper) The chance that all of countably many independent events occur is the infinite product of their chances.
-/
theorem hasProd_prob_iInter (A : ℕ → Set Ω) (hA : ∀ t, MeasurableSet (A t))
    (hind : iIndepSet A μ) : HasProd (fun t => μ.real (A t)) (μ.real (⋂ t, A t)) := by
  sorry

/-- (helper) `∏ (n = 2, …, T + 1), (1 − 1 / n ^ 2) = (T + 2) / (2 (T + 1))`. -/
theorem prod_one_sub_sq (T : ℕ) :
    ∏ t ∈ range T, (1 - ((t : ℝ) + 2) ^ (-(2 : ℝ))) = ((T : ℝ) + 2) / (2 * ((T : ℝ) + 1)) := by
  sorry

/-- **The exact order when the level keeps nothing from round to round (Proposition 11.16(c)).** The doses are
independent with `P(W > y) = exp (−θ0 y)`, round `t` does work `c / log (t + 2)`, and nothing is left of it the round
after. The chance of never passing `x` is `∏ t, (1 − (t + 2) ^ (−θ0 x / c))`. It is zero when `c ≥ θ0 x`, positive when
`c < θ0 x`, and exactly `1 / 2` when `c = θ0 x / 2`. -/
theorem log_decline_memoryless (W : ℕ → Ω → ℝ) (x c θ0 : ℝ) (hx : 0 < x) (hc : 0 < c)
    (hθ0 : 0 < θ0) (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W μ)
    (htail : ∀ t y, 0 ≤ y → μ.real {ω | y < W t ω} = Real.exp (-(θ0 * y))) :
    HasProd (fun t : ℕ => 1 - ((t : ℝ) + 2) ^ (-(θ0 * x / c)))
      (μ.real {ω | ∀ t : ℕ, c / Real.log ((t : ℝ) + 2) * W t ω ≤ x}) ∧
    (θ0 * x ≤ c → μ.real {ω | ∀ t : ℕ, c / Real.log ((t : ℝ) + 2) * W t ω ≤ x} = 0) ∧
    (c < θ0 * x → 0 < μ.real {ω | ∀ t : ℕ, c / Real.log ((t : ℝ) + 2) * W t ω ≤ x}) ∧
    (c = θ0 * x / 2 → μ.real {ω | ∀ t : ℕ, c / Real.log ((t : ℝ) + 2) * W t ω ≤ x} = 1 / 2) := by
  sorry

end Veil.Recovering
