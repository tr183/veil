/-
veil: release 55, harm that recovers: the exact order of the average work, constant work under uneven recovery, the
printed schedule, and exponential doses (Propositions 11.16, 11.18, and 11.19). STATEMENTS, 22 December 2026.
Every proof here is `sorry`. The proof file `Veil/RecoveringIII.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib

/-!
# Veil.RecoveringIII: harm that recovers: the printed schedule, the exact orders, and exponential doses

Version 5's numbers. It completes `Veil.Recovering`, does not import it, and restates the helpers it needs.

1. Proposition 11.19: `constant_work_iff_uniform`: some positive constant work stands forever exactly when recovery is
   uniform over windows. `largest_constant_work`: the largest is `x / (g · sup S)`. `constant_work_certified`: it stands
   also when recovery is only known to be at least the certified one.
2. After Proposition 11.18, the exact order: `renewal_order`: for residues that never increase, the renewal schedule
   holds the level at exactly the threshold, and no schedule does more than twice its total work.
3. Proposition 11.16(a) with the exact product as first factor: `product_bound`, `product_forever`. The printed schedule
   `θ x / (A + ln ((t + 1) (t + 2) / ε))`, rounds counted from 0: `printed_ratio_iff` (the exact condition on `A`),
   `printed_schedule` (from one moment `φ`), `product_schedule` (from the product), `exponential_schedule` (for doses
   with exponential tails), `printed_total_work` (the total work has no bound).
4. Exponential tails at the critical rate itself, as in the paper's example: `critical_tail`, `critical_schedule`.
5. Proposition 11.16(c), the exact order for exponential doses with a level that carries over: `one_series_decides`,
   `exact_order`, `any_tolerance_below`, `charge_finite_iff`. `exponential_doses_exist`: the premises are not empty.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal Topology

namespace Veil.RecoveringIII

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### 1. Constant work when recovery varies over time (Proposition 11.19) -/

/-- (helper) The level is at least one round's dose. -/
theorem one_le_level (a S : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (hS0 : S 0 = 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) : ∀ t, 1 ≤ S t := by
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

/-- (helper) Uniform recovery bounds the level. If over every window of `N` rounds at most a share `q < 1` is left, the
level of unit work is at most `N / (1 − q)` forever. -/
theorem level_le_of_uniform (a S : ℕ → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hS0 : S 0 = 1) (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) (N : ℕ) (hN : 1 ≤ N) (q : ℝ)
    (hq : q < 1) (hw : ∀ s, ∏ j ∈ range N, a (s + 1 + j) ≤ q) :
    ∀ t, S t ≤ N / (1 - q) := by
  sorry

/-- (helper) The level is bounded exactly when recovery is uniform (`Veil.Recovering`, same name). Round `j` leaves a
share `a j ∈ [0, 1]` of the level and adds one dose. The level is bounded forever if and only if there are a length
`N ≥ 1` and a share `q < 1` such that every window of `N` consecutive rounds leaves at most `q`. -/
theorem bounded_iff_uniform (a S : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1)
    (hS0 : S 0 = 1) (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) :
    BddAbove (Set.range S) ↔
      ∃ N : ℕ, 1 ≤ N ∧ ∃ q : ℝ, q < 1 ∧ ∀ s, ∏ j ∈ range N, a (s + j) ≤ q := by
  sorry

/-- (helper) Work that adds `d` in every round holds the level at `d` times the level of unit work. -/
theorem level_const (a S X : ℕ → ℝ) (d : ℝ) (hS0 : S 0 = 1)
    (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t) (hX0 : X 0 = d)
    (hX : ∀ t, X (t + 1) = a (t + 1) * X t + d) : ∀ t, X t = d * S t := by
  sorry

/-- **Constant work and uniform recovery (Proposition 11.19).** Round `j` leaves a share `a j ∈ [0, 1]` of the level,
and one unit of work adds `g > 0`. Some positive constant work `w` keeps the level at most `x > 0` in every round if
and only if there are a length `N ≥ 1` and a share `q < 1` such that every window of `N` consecutive rounds leaves at
most `q`. -/
theorem constant_work_iff_uniform (a : ℕ → ℝ) (x g : ℝ) (hx : 0 < x) (hg : 0 < g)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) :
    (∃ w, 0 < w ∧ ∀ X : ℕ → ℝ, X 0 = g * w → (∀ t, X (t + 1) = a (t + 1) * X t + g * w) →
        ∀ t, X t ≤ x) ↔
      ∃ N : ℕ, 1 ≤ N ∧ ∃ q : ℝ, q < 1 ∧ ∀ s, ∏ j ∈ range N, a (s + j) ≤ q := by
  sorry

/-- (helper) A multiple of a bounded level is at most `x` in every round exactly when it is at the supremum. -/
theorem mul_level_le_iff (S : ℕ → ℝ) (x g w : ℝ) (hg : 0 < g) (h1 : ∀ t, 1 ≤ S t)
    (hb : BddAbove (Set.range S)) (hw : 0 ≤ w) :
    (∀ t, g * w * S t ≤ x) ↔ w ≤ x / (g * ⨆ t, S t) := by
  sorry

/-- **The largest constant work (Proposition 11.19).** With `S` the level of unit work, bounded, constant work `w ≥ 0`
that adds `g > 0` a unit keeps the level at most `x` in every round if and only if `w ≤ x / (g · sup S)`. Boundedness
is asked because Lean gives an unbounded set of reals the supremum `0`. -/
theorem largest_constant_work (a S X : ℕ → ℝ) (x g w : ℝ) (hg : 0 < g) (ha0 : ∀ j, 0 ≤ a j)
    (hS0 : S 0 = 1) (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t)
    (hb : BddAbove (Set.range S)) (hw : 0 ≤ w) (hX0 : X 0 = g * w)
    (hX : ∀ t, X (t + 1) = a (t + 1) * X t + g * w) :
    (∀ t, X t ≤ x) ↔ w ≤ x / (g * ⨆ t, S t) := by
  sorry

/-- **Certified recovery is enough.** If each round leaves at most the certified share `a j` of the level and adds at
most `g · w`, with `0 ≤ w ≤ x / (g · sup S)`, the level is at most `x` in every round. -/
theorem constant_work_certified (a S X : ℕ → ℝ) (x g w : ℝ) (hg : 0 < g) (ha0 : ∀ j, 0 ≤ a j)
    (hS0 : S 0 = 1) (hS : ∀ t, S (t + 1) = 1 + a (t + 1) * S t)
    (hb : BddAbove (Set.range S)) (hw : 0 ≤ w) (hwx : w ≤ x / (g * ⨆ t, S t)) (hX0 : X 0 ≤ g * w)
    (hX : ∀ t, X (t + 1) ≤ a (t + 1) * X t + g * w) : ∀ t, X t ≤ x := by
  sorry

/-! ### 2. The exact order of the average work (after Proposition 11.18) -/

/-- The renewal schedule of the residues `h`: one unit in round 0, and in round `t + 1` exactly what the work of the
rounds before loses in that round, `∑ s ≤ t, (h (t − s) − h (t + 1 − s)) · (work of round s)`. -/
noncomputable def renewalWork (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => ∑ s : Fin (t + 1), (h (t - s) - h (t + 1 - s)) * renewalWork h s
  termination_by t => t
  decreasing_by exact s.2

/-- (helper) The recursion of the renewal schedule as a sum over `range`. -/
theorem renewalWork_succ (h : ℕ → ℝ) (t : ℕ) :
    renewalWork h (t + 1) = ∑ s ∈ range (t + 1), (h (t - s) - h (t + 1 - s)) * renewalWork h s := by
  sorry

/-- (helper) For residues that never increase, the renewal schedule asks for no negative work. -/
theorem renewalWork_nonneg (h : ℕ → ℝ) (hh : Antitone h) (t : ℕ) : 0 ≤ renewalWork h t := by
  sorry

/-- (helper) The renewal schedule holds the level of its work at exactly 1. -/
theorem renewalWork_level (h : ℕ → ℝ) (h0 : h 0 = 1) (t : ℕ) :
    ∑ s ∈ range (t + 1), h (t - s) * renewalWork h s = 1 := by
  sorry

/-- (helper) Summing the level over the rounds counts the work of round `s` once for every residue it has shown. -/
theorem sum_level_eq (h w : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, ∑ s ∈ range (t + 1), h (t - s) * w s
      = ∑ s ∈ range T, (∑ k ∈ range (T - s), h k) * w s := by
  sorry

/-- **The exact order of the average work (after Proposition 11.18).** Let the residues `h` be at least `0`, never
increase, and start at `h 0 = 1`, and write `H t = h 0 + ... + h t`. The renewal schedule `x · renewalWork h` is at
least `0`, holds the level at exactly `x` in every round, and does at least `(t + 1) x / H t` of work through round
`t`. No work `w ≥ 0` that keeps the level at most `x` does more than `(2 t + 1) x / H t`. -/
theorem renewal_order (h : ℕ → ℝ) (x : ℝ) (hx : 0 ≤ x) (hh : ∀ k, 0 ≤ h k) (hanti : Antitone h)
    (h0 : h 0 = 1) :
    (∀ s, 0 ≤ x * renewalWork h s) ∧
    (∀ t, ∑ s ∈ range (t + 1), h (t - s) * (x * renewalWork h s) = x) ∧
    (∀ t : ℕ, ((t : ℝ) + 1) * x / ∑ k ∈ range (t + 1), h k
      ≤ ∑ s ∈ range (t + 1), x * renewalWork h s) ∧
    ∀ w : ℕ → ℝ, (∀ s, 0 ≤ w s) → (∀ t, ∑ s ∈ range (t + 1), h (t - s) * w s ≤ x) →
      ∀ t : ℕ, ∑ s ∈ range (t + 1), w s ≤ (2 * (t : ℝ) + 1) * x / ∑ k ∈ range (t + 1), h k := by
  sorry

/-! ### 3. Exponential moments given every past -/

/-- (helper) If `U` has mean at most `C` on every event of the past, then `E[G · U] ≤ C · E[G]` for every nonnegative
`G` fixed by the past. -/
theorem lintegral_mul_le_of_past {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (hm : m ≤ mΩ) (U : Ω → ℝ≥0∞)
    (hU : Measurable U) (C : ℝ≥0∞)
    (h : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, U ω ∂μ ≤ C * μ A) (G : Ω → ℝ≥0∞)
    (hG : Measurable[m] G) : ∫⁻ ω, G ω * U ω ∂μ ≤ C * ∫⁻ ω, G ω ∂μ := by
  sorry

/-- (helper) A bound on Mathlib's conditional expectation of an integrable `f ≥ 0` is a bound on its mean over every
event of the past. -/
theorem past_of_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (f : Ω → ℝ) (C : ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (hf : Integrable f μ)
    (hcond : μ[f | m] ≤ᵐ[μ] fun _ => C) (A : Set Ω) (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, ENNReal.ofReal (f ω) ∂μ ≤ ENNReal.ofReal C * μ A := by
  sorry

/-- (helper) If `exp z` is integrable, so is `exp (l z)` for `l ∈ [0, 1]`. -/
theorem integrable_exp_mul [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZ : Measurable Z) (l : ℝ)
    (hl : l ∈ Set.Icc (0 : ℝ) 1) (hint : Integrable (fun ω => Real.exp (Z ω)) μ) :
    Integrable (fun ω => Real.exp (l * Z ω)) μ := by
  sorry

/-- (helper) `E[exp (θ V) | past] ≤ φ` gives `E[exp (l θ V) | past] ≤ φ ^ l` for `l ∈ [0, 1]` (Jensen's inequality,
conditionally), on every event of the past. -/
theorem past_tilt {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (Z : Ω → ℝ) (hZ : Measurable Z) (φ l : ℝ) (hφ : 1 ≤ φ)
    (hl : l ∈ Set.Icc (0 : ℝ) 1) (hint : Integrable (fun ω => Real.exp (Z ω)) μ)
    (hcond : μ[fun ω => Real.exp (Z ω) | m] ≤ᵐ[μ] fun _ => φ) (A : Set Ω)
    (hA : MeasurableSet[m] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * Z ω)) ∂μ ≤ ENNReal.ofReal (φ ^ l) * μ A := by
  sorry

/-! ### 4. The product bound for a level that carries over -/

/-- The level that starts empty, keeps the share `r0` in each round, and gains `w t · W t` in round `t`. -/
def carried (r0 : ℝ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | t + 1 => fun ω => r0 * carried r0 w W t ω + w t * W t ω

/-- (helper) The level after round `t` is known once the doses of rounds `0, …, t − 1` are. -/
theorem carried_past (F : Filtration ℕ mΩ) (r0 : ℝ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (hWm : ∀ t, Measurable[F (t + 1)] (W t)) (t : ℕ) : Measurable[F t] (carried r0 w W t) := by
  sorry

/-- (helper) A level that recovers at least the certified share and gains at most `w t · W t` is at most the level of
`carried`. -/
theorem le_carried (r0 : ℝ) (hr0 : 0 ≤ r0) (w : ℕ → ℝ) (W X : ℕ → Ω → ℝ)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + w t * W t ω) :
    ∀ᵐ ω ∂μ, ∀ t, X t ω ≤ carried r0 w W t ω := by
  sorry

omit mΩ in
/-- (helper) One round of the level over its work: the old value keeps the factor `r0 · w t / w (t + 1)`. -/
theorem carried_div_succ (r0 : ℝ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ) (hw : ∀ t, 0 < w t) (t : ℕ) (ω : Ω) :
    carried r0 w W (t + 1 + 1) ω / w (t + 1)
      = r0 * w t / w (t + 1) * (carried r0 w W (t + 1) ω / w t) + W (t + 1) ω := by
  sorry

/-- (helper) A product of two numbers of which one is at most `1` and the other lies in `[0, 1]` is at most `1`. -/
theorem unit_mul_le {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  sorry

/-- (helper) That factor lies between `0` and `r0 / β`. -/
theorem carry_factor (r0 β : ℝ) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hβ : 0 < β)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    0 ≤ r0 * w t / w (t + 1) ∧ r0 * w t / w (t + 1) ≤ r0 / β := by
  sorry

/-- (helper) **The exponential moment of the level over the work, at every tilt.** `Ψ l` bounds the mean of
`exp (l θ W t)` on every event of the past and does not fall in `l`. -/
theorem moment_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (r0 β θ : ℝ) (Ψ : ℝ → ℝ≥0∞) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hβ : 0 < β) (hrβ : r0 ≤ β)
    (hWm : ∀ t, Measurable[F (t + 1)] (W t)) (hΨ : MonotoneOn Ψ (Set.Icc 0 1))
    (hpast : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ A, MeasurableSet[F t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * (θ * W t ω))) ∂μ ≤ Ψ l * μ A)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    ∀ l ∈ Set.Icc (0 : ℝ) 1,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (l * (θ * (carried r0 w W (t + 1) ω / w t)))) ∂μ
        ≤ ∏ k ∈ range (t + 1), Ψ (l * (r0 / β) ^ k) := by
  sorry

/-- (helper) The moment at full tilt: either the doses are at least `0` or `Ψ` does not fall. For doses at least `0`,
`Ψ l` can be replaced by its least value on `[l, 1]`, which does not fall. -/
theorem full_moment_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (r0 β θ : ℝ) (Ψ : ℝ → ℝ≥0∞) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hβ : 0 < β) (hrβ : r0 ≤ β)
    (hθ : 0 < θ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hΨ : (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) ∨ MonotoneOn Ψ (Set.Icc 0 1))
    (hpast : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ A, MeasurableSet[F t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * (θ * W t ω))) ∂μ ≤ Ψ l * μ A)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (carried r0 w W (t + 1) ω / w t))) ∂μ
      ≤ ∏ k ∈ range (t + 1), Ψ ((r0 / β) ^ k) := by
  sorry

/-- (helper) The chance of being above `x` after round `t`, from the moment (Markov's inequality). -/
theorem round_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (x r0 β θ : ℝ) (Ψ : ℝ → ℝ≥0∞) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hβ : 0 < β) (hrβ : r0 ≤ β)
    (hθ : 0 < θ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hΨ : (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) ∨ MonotoneOn Ψ (Set.Icc 0 1))
    (hpast : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ A, MeasurableSet[F t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * (θ * W t ω))) ∂μ ≤ Ψ l * μ A)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    μ {ω | x < carried r0 w W (t + 1) ω}
      ≤ (∏ k ∈ range (t + 1), Ψ ((r0 / β) ^ k)) * ENNReal.ofReal (Real.exp (-(θ * x / w t))) := by
  sorry

/-- (helper) The chance that a dominated level is ever above `x ≥ 0` is at most the sum of the rounds' chances for
`carried`. -/
theorem ever_le (r0 : ℝ) (hr0 : 0 ≤ r0) (w : ℕ → ℝ) (W X : ℕ → Ω → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + w t * W t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ∑' t, μ {ω | x < carried r0 w W (t + 1) ω} := by
  sorry

/-- (helper) A bound on the conditional moment at every tilt, in the form the lemmas above use, with its sign. -/
theorem past_of_cond [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W : ℕ → Ω → ℝ) (θ : ℝ)
    (ψ : ℝ → ℝ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1,
      μ[fun ω => Real.exp (l * (θ * W t ω)) | F t] ≤ᵐ[μ] fun _ => ψ l) :
    (∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ A, MeasurableSet[F t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * (θ * W t ω))) ∂μ ≤ ENNReal.ofReal (ψ l) * μ A) ∧
    ∀ l ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ψ l := by
  sorry

/-- **The product bound, one round (Proposition 11.16(a), with the exact product).** Each round leaves at most the
share `r0` of the level and adds at most `w t · W t`. The doses may depend on the past, with `E[exp (l θ W t) | past] ≤
ψ l` for every `l ∈ [0, 1]`, and either no dose is negative or `ψ` does not fall. The work falls no faster than by `β ≥
r0` a round. Then the chance that the level after round `t` passes `x` is at most `∏ k ≤ t, ψ ((r0 / β) ^ k) · exp (−θ
x / w t)`. -/
theorem product_bound [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ)
    (W X : ℕ → Ω → ℝ) (x r0 β θ : ℝ) (ψ : ℝ → ℝ) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hβ : 0 < β)
    (hrβ : r0 ≤ β) (hθ : 0 < θ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hψ : (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) ∨ MonotoneOn ψ (Set.Icc 0 1))
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1,
      μ[fun ω => Real.exp (l * (θ * W t ω)) | F t] ≤ᵐ[μ] fun _ => ψ l)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + w t * W t ω)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    μ.real {ω | x < X (t + 1) ω}
      ≤ (∏ k ∈ range (t + 1), ψ ((r0 / β) ^ k)) * Real.exp (-(θ * x / w t)) := by
  sorry

/-- **The product bound, forever.** Under the premises of `product_bound`, the chance of ever passing `x ≥ 0` is at
most the sum of the rounds' bounds. -/
theorem product_forever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ)
    (W X : ℕ → Ω → ℝ) (x r0 β θ : ℝ) (ψ : ℝ → ℝ) (hx : 0 ≤ x) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0)
    (hβ : 0 < β) (hrβ : r0 ≤ β) (hθ : 0 < θ) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hψ : (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) ∨ MonotoneOn ψ (Set.Icc 0 1))
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1,
      μ[fun ω => Real.exp (l * (θ * W t ω)) | F t] ≤ᵐ[μ] fun _ => ψ l)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + w t * W t ω)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) :
    μ {ω | ∃ t, x < X t ω}
      ≤ ∑' t, ENNReal.ofReal ((∏ k ∈ range (t + 1), ψ ((r0 / β) ^ k)) * Real.exp (-(θ * x / w t))) := by
  sorry

/-! ### 5. The printed schedule -/

/-- The schedule Proposition 11.16(a) prints, `θ x / (A + ln ((t + 1) (t + 2) / ε))`, rounds counted from 0. -/
noncomputable def printedWork (θ x A ε : ℝ) (t : ℕ) : ℝ :=
  θ * x / (A + Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2) / ε))

/-- (helper) The logarithm in the schedule rises by less in every later round, and rises. -/
theorem printed_log_step (ε : ℝ) (hε : 0 < ε) (t : ℕ) :
    Real.log (2 / ε) ≤ Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2) / ε) ∧
    Real.log ((((t + 1 : ℕ) : ℝ) + 1) * (((t + 1 : ℕ) : ℝ) + 2) / ε)
        - Real.log (((t : ℝ) + 1) * ((t : ℝ) + 2) / ε)
      ≤ Real.log (6 / ε) - Real.log (2 / ε) := by
  sorry

/-- **The exact condition on `A`.** Let the schedule start positive. It falls no faster than by `β` in every round if
and only if it does so in the first, `β (A + ln (6 / ε)) ≤ A + ln (2 / ε)`; for `β < 1` this says
`A ≥ (β ln (6 / ε) − ln (2 / ε)) / (1 − β)`. -/
theorem printed_ratio_iff (θ x A ε β : ℝ) (hθx : 0 < θ * x) (hε : 0 < ε)
    (hpos : 0 < A + Real.log (2 / ε)) :
    ((∀ t, β * printedWork θ x A ε t ≤ printedWork θ x A ε (t + 1)) ↔
      β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε)) ∧
    (β < 1 → (β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε) ↔
      (β * Real.log (6 / ε) - Real.log (2 / ε)) / (1 - β) ≤ A)) := by
  sorry

/-- (helper) `∑ t, 1 / ((t + 1) (t + 2)) ≤ 1`, in partial sums. -/
theorem sum_telescope (T : ℕ) :
    ∑ t ∈ range T, 1 / (((t : ℝ) + 1) * ((t : ℝ) + 2)) = 1 - 1 / ((T : ℝ) + 1) := by
  sorry

/-- (helper) If on the printed schedule every round's chance is at most `exp A · exp (−θ x / w t)`, the chances sum to
at most `ε`. -/
theorem printed_sum_le (θ x A ε : ℝ) (hθx : 0 < θ * x) (hε : 0 < ε) (hpos : 0 < A + Real.log (2 / ε))
    (p : ℕ → ℝ≥0∞)
    (hp : ∀ t, p t ≤ ENNReal.ofReal (Real.exp A)
      * ENNReal.ofReal (Real.exp (-(θ * x / printedWork θ x A ε t)))) :
    ∑' t, p t ≤ ENNReal.ofReal ε := by
  sorry

/-- (helper) The printed schedule, for any bound `Ψ` on the moments, with `exp A` above every partial product. -/
theorem schedule_core [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ)
    (x r0 β θ A ε : ℝ) (Ψ : ℝ → ℝ≥0∞) (hx : 0 < x) (hr0 : 0 ≤ r0) (hβ : 0 < β) (hrβ : r0 ≤ β)
    (hθ : 0 < θ) (hε : 0 < ε) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hΨ : (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) ∨ MonotoneOn Ψ (Set.Icc 0 1))
    (hpast : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ A, MeasurableSet[F t] A →
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * (θ * W t ω))) ∂μ ≤ Ψ l * μ A)
    (hA : ∀ n, ∏ k ∈ range n, Ψ ((r0 / β) ^ k) ≤ ENNReal.ofReal (Real.exp A))
    (hAβ : β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + printedWork θ x A ε t * W t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ENNReal.ofReal ε := by
  sorry

/-- **The printed schedule, with the exact product (Proposition 11.16(a)).** If `exp A` is at least every partial
product of `ψ ((r0 / β) ^ k)` and `β (A + ln (6 / ε)) ≤ A + ln (2 / ε)`, then work `θ x / (A + ln ((t + 1) (t + 2) /
ε))` keeps the chance of ever passing `x` at most `ε`. -/
theorem product_schedule [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ)
    (x r0 β θ A ε : ℝ) (ψ : ℝ → ℝ) (hx : 0 < x) (hr0 : 0 ≤ r0) (hβ : 0 < β) (hrβ : r0 ≤ β)
    (hθ : 0 < θ) (hε : 0 < ε) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hψ : (∀ t, ∀ᵐ ω ∂μ, 0 ≤ W t ω) ∨ MonotoneOn ψ (Set.Icc 0 1))
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, ∀ l ∈ Set.Icc (0 : ℝ) 1,
      μ[fun ω => Real.exp (l * (θ * W t ω)) | F t] ≤ᵐ[μ] fun _ => ψ l)
    (hA : ∀ n, ∏ k ∈ range n, ψ ((r0 / β) ^ k) ≤ Real.exp A)
    (hAβ : β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + printedWork θ x A ε t * W t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ENNReal.ofReal ε := by
  sorry

/-- **The printed schedule (Proposition 11.16(a)).** Each round leaves at most the share `r0 < β` of the level and adds
at most `w t · W t`, where `E[exp (θ W t) | past] ≤ φ` with `φ ≥ 1`. If `A ≥ ln φ / (1 − r0 / β)`, the logarithm of the
first factor, and `β (A + ln (6 / ε)) ≤ A + ln (2 / ε)`, then work `w t = θ x / (A + ln ((t + 1) (t + 2) / ε))` keeps
the chance of ever passing `x` at most `ε`. A dose may be negative. -/
theorem printed_schedule [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ)
    (x r0 β θ φ A ε : ℝ) (hx : 0 < x) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ : 0 < θ) (hφ : 1 ≤ φ)
    (hε : 0 < ε) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (hint : ∀ t, Integrable (fun ω => Real.exp (θ * W t ω)) μ)
    (hcond : ∀ t, μ[fun ω => Real.exp (θ * W t ω) | F t] ≤ᵐ[μ] fun _ => φ)
    (hA : Real.log φ / (1 - r0 / β) ≤ A)
    (hAβ : β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + printedWork θ x A ε t * W t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ENNReal.ofReal ε := by
  sorry

/-- **The total work has no bound** on the printed schedule, though each round's work falls to zero. -/
theorem printed_total_work (θ x A ε : ℝ) (hθx : 0 < θ * x) (hε : 0 < ε)
    (hpos : 0 < A + Real.log (2 / ε)) :
    Tendsto (fun T => ∑ t ∈ range T, printedWork θ x A ε t) atTop atTop ∧
    Tendsto (printedWork θ x A ε) atTop (𝓝 0) := by
  sorry

/-! ### 6. Doses with exponential tails -/

/-- (helper) The layer-cake formula for the exponential moment of the positive part. -/
theorem layer_cake_exp (ν : Measure Ω) (V : Ω → ℝ) (hV : Measurable V) (s : ℝ) (hs : 0 ≤ s) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * max (V ω) 0)) ∂ν
      = ν Set.univ + ∫⁻ u in Set.Ioi 0, ν {ω | u < V ω} * ENNReal.ofReal (s * Real.exp (s * u)) := by
  sorry

/-- (helper) The tail integral of an exponential law against `s exp (s u)`. -/
theorem lintegral_exp_tail (θ0 s : ℝ) (hs : 0 ≤ s) (hs0 : s < θ0) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(θ0 * u))) * ENNReal.ofReal (s * Real.exp (s * u))
      = ENNReal.ofReal (s / (θ0 - s)) := by
  sorry

/-- (helper) The exponential moment under an exponential tail bound, at any tilt `s ≤ θ0`; at `s = θ0` the bound is
infinite and says nothing. -/
theorem exp_moment_le (ν : Measure Ω) (V : Ω → ℝ) (hV : Measurable V) (θ0 s : ℝ) (hs : 0 ≤ s)
    (hs0 : s ≤ θ0) (hθ0 : 0 < θ0)
    (h : ∀ y, 0 ≤ y → ν {ω | y < V ω} ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * ν Set.univ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * V ω)) ∂ν
      ≤ (ENNReal.ofReal (1 - s / θ0))⁻¹ * ν Set.univ := by
  sorry

/-- **The moment of an exponential dose.** If `P(V > y) = exp (−θ0 y)` for every `y ≥ 0`, then
`E[exp (s V)] = 1 / (1 − s / θ0) = θ0 / (θ0 − s)` for `0 ≤ s < θ0`. -/
theorem exponential_moment [IsProbabilityMeasure μ] (V : Ω → ℝ) (hV : Measurable V) (θ0 s : ℝ)
    (hs : 0 ≤ s) (hs0 : s < θ0)
    (htail : ∀ y, 0 ≤ y → μ.real {ω | y < V ω} = Real.exp (-(θ0 * y))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * V ω)) ∂μ = ENNReal.ofReal (1 / (1 - s / θ0)) ∧
    1 / (1 - s / θ0) = θ0 / (θ0 - s) := by
  sorry

/-- (helper) A bound on Mathlib's conditional probability of `{y < V}` is a bound on every event of the past. -/
theorem past_of_condProb {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (V : Ω → ℝ) (hV : Measurable V) (y c : ℝ)
    (h : μ⟦{ω | y < V ω} | m⟧ ≤ᵐ[μ] fun _ => c) (A : Set Ω) (hA : MeasurableSet[m] A) :
    μ ({ω | y < V ω} ∩ A) ≤ ENNReal.ofReal c * μ A := by
  sorry

/-- (helper) The bound on the moments that exponential tails give: `1 / (1 − l θ / θ0)`, infinite at `l θ = θ0`. -/
theorem past_of_tail [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W : ℕ → Ω → ℝ) (θ θ0 : ℝ)
    (hθ : 0 ≤ θ) (hθ0 : 0 < θ0) (hle : θ ≤ θ0) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → ∀ A, MeasurableSet[F t] A →
      μ ({ω | y < W t ω} ∩ A) ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * μ A)
    (t : ℕ) (l : ℝ) (hl : l ∈ Set.Icc (0 : ℝ) 1) (A : Set Ω) (hA : MeasurableSet[F t] A) :
    ∫⁻ ω in A, ENNReal.ofReal (Real.exp (l * (θ * W t ω))) ∂μ
      ≤ (ENNReal.ofReal (1 - θ / θ0 * l))⁻¹ * μ A := by
  sorry

/-- (helper) That bound does not fall in the tilt. -/
theorem tail_moment_mono (q : ℝ) (hq : 0 ≤ q) :
    MonotoneOn (fun l : ℝ => (ENNReal.ofReal (1 - q * l))⁻¹) (Set.Icc 0 1) := by
  sorry

/-- (helper) Products of `1 / (1 − q r ^ k)` in `[0, ∞]` and in the reals agree. -/
theorem prod_inv_ofReal (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (n : ℕ) :
    ∏ k ∈ range n, (ENNReal.ofReal (1 - q * r ^ k))⁻¹
      = ENNReal.ofReal (∏ k ∈ range n, (1 - q * r ^ k)⁻¹) := by
  sorry

/-- **The first factor by finite arithmetic.** For `0 ≤ q < 1` and `0 ≤ r < 1`, every partial product of
`1 / (1 − q r ^ k)` is at most its first `K` factors times `exp (q r ^ K / ((1 − q r ^ K) (1 − r)))`. -/
theorem first_factor_le (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r < 1) (K n : ℕ) :
    ∏ k ∈ range n, (1 - q * r ^ k)⁻¹
      ≤ (∏ k ∈ range K, (1 - q * r ^ k)⁻¹)
        * Real.exp (q * r ^ K / ((1 - q * r ^ K) * (1 - r))) := by
  sorry

/-- (helper) If `A` is at least the finite sum a script computes, `exp A` is above every partial product. -/
theorem first_factor_le_exp (q r A : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (K : ℕ) (hA : ∑ k ∈ range K, -Real.log (1 - q * r ^ k)
      + q * r ^ K / ((1 - q * r ^ K) * (1 - r)) ≤ A) (n : ℕ) :
    ∏ k ∈ range n, (1 - q * r ^ k)⁻¹ ≤ Real.exp A := by
  sorry

/-- **The printed schedule for doses with exponential tails (Proposition 11.16(a)).** Given every past, a dose
passes `y` with chance at most `exp (−θ0 y)`, for every `y ≥ 0`. Take `0 < θ < θ0`, `r0 < β`, and write `q = θ / θ0`
and `r = r0 / β`. If `A` is at least `∑ k < K, −ln (1 − q r ^ k) + q r ^ K / ((1 − q r ^ K) (1 − r))` for some `K`, and
`β (A + ln (6 / ε)) ≤ A + ln (2 / ε)`, then work `θ x / (A + ln ((t + 1) (t + 2) / ε))` keeps the chance of ever passing
`x` at most `ε`. -/
theorem exponential_schedule [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ)
    (x r0 β θ θ0 A ε : ℝ) (K : ℕ) (hx : 0 < x) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ : 0 < θ)
    (hθ0 : θ < θ0) (hε : 0 < ε) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω} | F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ0 * y)))
    (hA : ∑ k ∈ range K, -Real.log (1 - θ / θ0 * (r0 / β) ^ k)
      + θ / θ0 * (r0 / β) ^ K / ((1 - θ / θ0 * (r0 / β) ^ K) * (1 - r0 / β)) ≤ A)
    (hAβ : β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + printedWork θ x A ε t * W t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ENNReal.ofReal ε := by
  sorry

/-! ### 7. Exponential tails at the critical rate -/

/-- (helper) A tail bound given every past holds at a threshold `G` fixed by the past:
`P(V > G) ≤ E[exp (−θ0 G)]`. -/
theorem tail_at_past {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (V : Ω → ℝ) (θ0 : ℝ) (hθ0 : 0 < θ0)
    (h : ∀ y, 0 ≤ y → ∀ A, MeasurableSet[m] A →
      μ ({ω | y < V ω} ∩ A) ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * μ A)
    (G : Ω → ℝ) (hG : Measurable[m] G) :
    μ {ω | G ω < V ω} ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-(θ0 * G ω))) ∂μ := by
  sorry

/-- (helper) The bound of `critical_tail`, with the tail given on every event of the past. -/
theorem critical_core [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (r0 β θ0 : ℝ) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ0 : 0 < θ0)
    (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → ∀ A, MeasurableSet[F t] A →
      μ ({ω | y < W t ω} ∩ A) ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * μ A)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (z : ℝ) (t : ℕ) :
    μ {ω | z < carried r0 w W (t + 1) ω / w t}
      ≤ ENNReal.ofReal (∏ k ∈ range t, (1 - r0 / β * (r0 / β) ^ k)⁻¹)
        * ENNReal.ofReal (Real.exp (-(θ0 * z))) := by
  sorry

/-- **The tail of the level at the critical rate.** Given every past, a dose passes `y` with chance at most
`exp (−θ0 y)`. The work falls no faster than by `β > r0` a round, and `r = r0 / β`. Then the level over the work passes
`z` with chance at most `∏ (1 ≤ k ≤ t), 1 / (1 − r ^ k) · exp (−θ0 z)`: the same rate `θ0` as a single dose. -/
theorem critical_tail [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (r0 β θ0 : ℝ) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ0 : 0 < θ0)
    (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω} | F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ0 * y)))
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (z : ℝ) (t : ℕ) :
    μ.real {ω | z < carried r0 w W (t + 1) ω / w t}
      ≤ (∏ k ∈ range t, (1 - (r0 / β) ^ (k + 1))⁻¹) * Real.exp (-(θ0 * z)) := by
  sorry

/-- (helper) `critical_core` for the level itself, with the threshold `x`. -/
theorem critical_round [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ) (W : ℕ → Ω → ℝ)
    (x r0 β θ0 : ℝ) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ0 : 0 < θ0)
    (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → ∀ A, MeasurableSet[F t] A →
      μ ({ω | y < W t ω} ∩ A) ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * μ A)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) (t : ℕ) :
    μ {ω | x < carried r0 w W (t + 1) ω}
      ≤ ENNReal.ofReal (∏ k ∈ range t, (1 - r0 / β * (r0 / β) ^ k)⁻¹)
        * ENNReal.ofReal (Real.exp (-(θ0 * x / w t))) := by
  sorry

/-- **The printed schedule at the critical rate (the example after Proposition 11.16).** As in `exponential_schedule`,
with `θ = θ0` itself: with `r = r0 / β`, if `A` is at least `∑ (1 ≤ k ≤ K), −ln (1 − r ^ k) + r ^ (K + 1) / ((1 − r ^
(K + 1)) (1 − r))` for some `K`, and `β (A + ln (6 / ε)) ≤ A + ln (2 / ε)`, then work `θ0 x / (A + ln ((t + 1) (t + 2)
/ ε))` keeps the chance of ever passing `x` at most `ε`. -/
theorem critical_schedule [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ)
    (x r0 β θ0 A ε : ℝ) (K : ℕ) (hx : 0 < x) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ0 : 0 < θ0)
    (hε : 0 < ε) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω} | F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ0 * y)))
    (hA : ∑ k ∈ range K, -Real.log (1 - (r0 / β) ^ (k + 1))
      + (r0 / β) ^ (K + 1) / ((1 - (r0 / β) ^ (K + 1)) * (1 - r0 / β)) ≤ A)
    (hAβ : β * (A + Real.log (6 / ε)) ≤ A + Real.log (2 / ε))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + printedWork θ0 x A ε t * W t ω) :
    μ {ω | ∃ t, x < X t ω} ≤ ENNReal.ofReal ε := by
  sorry

/-- **The chance of ever passing `x`, at the critical rate.** Each round leaves at most the share `r0` of the level and
adds at most `w t · W t`. Under the premises of `critical_tail`, the chance of ever passing `x ≥ 0` is at most the sum
over the rounds of `∏ (1 ≤ k ≤ t), 1 / (1 − r ^ k) · exp (−θ0 x / w t)`. -/
theorem critical_forever [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (w : ℕ → ℝ)
    (W X : ℕ → Ω → ℝ) (x r0 β θ0 : ℝ) (hx : 0 ≤ x) (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hrβ : r0 < β)
    (hθ0 : 0 < θ0) (hWm : ∀ t, Measurable[F (t + 1)] (W t))
    (htail : ∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω} | F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ0 * y)))
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω ≤ 0)
    (hX : ∀ t, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + w t * W t ω)
    (hβw : ∀ t, β * w t ≤ w (t + 1)) :
    μ {ω | ∃ t, x < X t ω} ≤ ∑' t, ENNReal.ofReal
      ((∏ k ∈ range t, (1 - (r0 / β) ^ (k + 1))⁻¹) * Real.exp (-(θ0 * x / w t))) := by
  sorry

/-! ### 8. One series decides: the exact order with a level that carries over -/

/-- (helper) What is known before round `t` when only the doses are seen: the doses of rounds `0, …, t − 1`. -/
def doseFiltration (W : ℕ → Ω → ℝ) (hWm : ∀ t, Measurable (W t)) : Filtration ℕ mΩ where
  seq t := ⨆ s ∈ Set.Iio t, MeasurableSpace.comap (W s) inferInstance
  mono' := fun _ _ h => biSup_mono fun _ hs => lt_of_lt_of_le hs h
  le' := fun _ => iSup₂_le fun s _ => (hWm s).comap_le

/-- (helper) The dose of round `t` is known after round `t`. -/
theorem dose_known (W : ℕ → Ω → ℝ) (hWm : ∀ t, Measurable (W t)) (t : ℕ) :
    Measurable[doseFiltration W hWm (t + 1)] (W t) := by
  sorry

/-- (helper) For independent doses a bound on each tail is a bound given every past. -/
theorem tail_of_indep (W : ℕ → Ω → ℝ) (θ0 : ℝ) (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W μ)
    (htail : ∀ t y, 0 ≤ y → μ.real {ω | y < W t ω} ≤ Real.exp (-(θ0 * y)))
    (t : ℕ) (y : ℝ) (hy : 0 ≤ y) (A : Set Ω) (hA : MeasurableSet[doseFiltration W hWm t] A) :
    μ ({ω | y < W t ω} ∩ A) ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * μ A := by
  sorry

/-- (helper) Independent doses at works `w t`: if the chances that a single round's dose alone passes `x` sum to
infinity, a level at least as high as the round's own dose passes `x` in infinitely many rounds, almost surely. -/
theorem exceeds_of_tsum_eq_top (w : ℕ → ℝ) (W X : ℕ → Ω → ℝ) (x : ℝ) (hw : ∀ t, 0 < w t)
    (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W μ)
    (hXW : ∀ t, ∀ᵐ ω ∂μ, w t * W t ω ≤ X t ω)
    (hsum : ∑' t, μ {ω | x / w t < W t ω} = ∞) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < X t ω := by
  sorry

/-- (helper) An exponential dose is positive. -/
theorem doses_pos [IsProbabilityMeasure μ] (W : ℕ → Ω → ℝ) (θ0 : ℝ) (hWm : ∀ t, Measurable (W t))
    (htail : ∀ t y, 0 ≤ y → μ.real {ω | y < W t ω} = Real.exp (-(θ0 * y))) :
    ∀ᵐ ω ∂μ, ∀ t, 0 < W t ω := by
  sorry

/-- (helper) The least schedule at least `w` that falls by no more than `β` in any round. -/
noncomputable def envelope (β : ℝ) (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0
  | t + 1 => max (w (t + 1)) (β * envelope β w t)

/-- (helper) The envelope is at least the schedule. -/
theorem le_envelope (β : ℝ) (w : ℕ → ℝ) (t : ℕ) : w t ≤ envelope β w t := by
  sorry

/-- (helper) Once the schedule falls by no more than `β`, the envelope is at most the schedule or a geometric rest. -/
theorem envelope_le (β : ℝ) (hβ : 0 < β) (w : ℕ → ℝ) (S : ℕ)
    (hS : ∀ t, S ≤ t → β * w t ≤ w (t + 1)) (j : ℕ) :
    envelope β w (j + S) ≤ max (w (j + S)) (β ^ j * envelope β w S) := by
  sorry

/-- (helper) The series of the envelope is finite when the series of the schedule is. -/
theorem envelope_series (β a : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (ha : 0 < a) (w : ℕ → ℝ)
    (hw : ∀ t, 0 < w t) (S : ℕ) (hS : ∀ t, S ≤ t → β * w t ≤ w (t + 1))
    (hsum : ∑' t, ENNReal.ofReal (Real.exp (-(a / w t))) ≠ ∞) :
    ∑' t, ENNReal.ofReal (Real.exp (-(a / envelope β w t))) ≠ ∞ := by
  sorry

/-- (helper) A schedule that in the end never falls has an infinite series. -/
theorem series_top_of_rising (a : ℝ) (ha : 0 < a) (w : ℕ → ℝ) (hw : ∀ t, 0 < w t) (S : ℕ)
    (hS : ∀ t, S ≤ t → w t ≤ w (t + 1)) : ∑' t, ENNReal.ofReal (Real.exp (-(a / w t))) = ∞ := by
  sorry

/-- **One series decides, for a level that carries over (Proposition 11.16(c)).** The doses are independent with `P(W t
> y) = exp (−θ0 y)`, each round leaves the share `r0` of the level, round `t` does work `w t > 0`, and from some round
on the work falls by no more than a factor `β > r0` in a round. If `∑ t, exp (−θ0 x / w t)` is infinite, the level
passes `x` in infinitely many rounds, almost surely. If it is finite, the chances of being above `x` have a finite sum,
and almost surely the level is above `x` in only finitely many rounds. -/
theorem one_series_decides (w : ℕ → ℝ) (W : ℕ → Ω → ℝ) (x r0 β θ0 : ℝ) (hx : 0 < x)
    (hw : ∀ t, 0 < w t) (hr0 : 0 ≤ r0) (hrβ : r0 < β) (hθ0 : 0 < θ0) (hWm : ∀ t, Measurable (W t))
    (hind : iIndepFun W μ)
    (htail : ∀ t y, 0 ≤ y → μ.real {ω | y < W t ω} = Real.exp (-(θ0 * y)))
    (hβw : ∀ᶠ t in atTop, β * w t ≤ w (t + 1)) :
    (∑' t, ENNReal.ofReal (Real.exp (-(θ0 * x / w t))) = ∞ →
      ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < carried r0 w W t ω) ∧
    (∑' t, ENNReal.ofReal (Real.exp (-(θ0 * x / w t))) ≠ ∞ →
      ∑' t, μ {ω | x < carried r0 w W t ω} ≠ ∞ ∧
      ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, carried r0 w W t ω ≤ x) := by
  sorry

/-- **The finite sum.** For every start `n`, `∑ t, (t + n) ^ (−θ x / c)` is finite exactly when `c < θ x`. It is the sum
of `exp (−θ x / w t)` for work `w t = c / ln (t + n)`. -/
theorem charge_finite_iff (θ x c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∑' t : ℕ, ENNReal.ofReal (((t : ℝ) + n) ^ (-(θ * x / c))) ≠ ∞ ↔ c < θ * x := by
  sorry

/-- (helper) On the schedule `c / ln (t + n)` the chance of a round is a power of `t + n`. -/
theorem log_charge (θ x c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    Real.exp (-(θ * x / (c / Real.log ((t : ℝ) + n)))) = ((t : ℝ) + n) ^ (-(θ * x / c)) := by
  sorry

/-- (helper) In the end `β · ln (m + 1) ≤ ln m`, for `0 ≤ β < 1`. -/
theorem log_ratio_eventually (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∀ᶠ m : ℕ in atTop, β * Real.log ((m : ℝ) + 1) ≤ Real.log m := by
  sorry

/-- (helper) One step of the schedule `c / ln (t + n)`. -/
theorem log_step (β c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 2 ≤ n) (t : ℕ)
    (h : β * Real.log (((t + n : ℕ) : ℝ) + 1) ≤ Real.log ((t + n : ℕ) : ℝ)) :
    β * (c / Real.log ((t : ℝ) + n)) ≤ c / Real.log (((t + 1 : ℕ) : ℝ) + n) := by
  sorry

/-- (helper) `any_tolerance_below`, with the tail given on every event of the past. -/
theorem tolerance_core (x r0 θ0 c : ℝ) (ε : ℝ≥0∞) (hε : ε ≠ 0) (hx : 0 < x) (hc : 0 < c)
    (hr0 : 0 ≤ r0) (hr1 : r0 < 1) (hθ0 : 0 < θ0) (hcx : c < θ0 * x) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (Ω : Type*) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ), (∀ t, Measurable[F (t + 1)] (W t)) →
        (∀ t y, 0 ≤ y → ∀ A, MeasurableSet[F t] A →
          μ ({ω | y < W t ω} ∩ A) ≤ ENNReal.ofReal (Real.exp (-(θ0 * y))) * μ A) →
        (∀ᵐ ω ∂μ, X 0 ω ≤ 0) →
        (∀ t : ℕ, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + c / Real.log ((t : ℝ) + n) * W t ω) →
        μ {ω | ∃ t, x < X t ω} ≤ ε := by
  sorry

/-- **Any tolerance is met below the critical constant.** Given every past, a dose passes `y` with chance at most
`exp (−θ0 y)`, and each round leaves at most the share `r0 < 1` of the level. If `c < θ0 x`, then for every `ε > 0`
there is a start `N`, fixed by the numbers alone, such that work `c / ln (t + n)` with `n ≥ N` keeps the chance of ever
passing `x` at most `ε`, for every such process of doses. -/
theorem any_tolerance_below (x r0 θ0 c : ℝ) (ε : ℝ≥0∞) (hε : ε ≠ 0) (hx : 0 < x) (hc : 0 < c)
    (hr0 : 0 ≤ r0) (hr1 : r0 < 1) (hθ0 : 0 < θ0) (hcx : c < θ0 * x) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (Ω : Type*) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (F : Filtration ℕ mΩ) (W X : ℕ → Ω → ℝ), (∀ t, Measurable[F (t + 1)] (W t)) →
        (∀ t y, 0 ≤ y → μ⟦{ω | y < W t ω} | F t⟧ ≤ᵐ[μ] fun _ => Real.exp (-(θ0 * y))) →
        (∀ᵐ ω ∂μ, X 0 ω ≤ 0) →
        (∀ t : ℕ, ∀ᵐ ω ∂μ, X (t + 1) ω ≤ r0 * X t ω + c / Real.log ((t : ℝ) + n) * W t ω) →
        μ {ω | ∃ t, x < X t ω} ≤ ε := by
  sorry

/-- **The exact order with a level that carries over (Proposition 11.16(c)).** The doses are independent with
`P(W t > y) = exp (−θ0 y)`, each round leaves the share `r0 < 1` of the level, and round `t` does work `c / ln (t + n)`.
(a) If `c ≥ θ0 x`, then for every start `n ≥ 2` the level passes `x` in infinitely many rounds, almost surely.
(b) If `c < θ0 x`, then for every start `n ≥ 2` the chances of being above `x` have a finite sum, and almost surely the
level is above `x` in only finitely many rounds. (c) If `c < θ0 x`, every tolerance `ε > 0` on the chance of ever
passing `x` is met from some start on. -/
theorem exact_order (W : ℕ → Ω → ℝ) (x r0 θ0 c : ℝ) (hx : 0 < x) (hc : 0 < c) (hr0 : 0 ≤ r0)
    (hr1 : r0 < 1) (hθ0 : 0 < θ0) (hWm : ∀ t, Measurable (W t)) (hind : iIndepFun W μ)
    (htail : ∀ t y, 0 ≤ y → μ.real {ω | y < W t ω} = Real.exp (-(θ0 * y))) :
    (θ0 * x ≤ c → ∀ n : ℕ, 2 ≤ n →
      ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, x < carried r0 (fun t : ℕ => c / Real.log ((t : ℝ) + n)) W t ω) ∧
    (c < θ0 * x → ∀ n : ℕ, 2 ≤ n →
      ∑' t, μ {ω | x < carried r0 (fun t : ℕ => c / Real.log ((t : ℝ) + n)) W t ω} ≠ ∞ ∧
      ∀ᵐ ω ∂μ, ∀ᶠ t in atTop, carried r0 (fun t : ℕ => c / Real.log ((t : ℝ) + n)) W t ω ≤ x) ∧
    (c < θ0 * x → ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      μ {ω | ∃ t, x < carried r0 (fun t : ℕ => c / Real.log ((t : ℝ) + n)) W t ω} ≤ ε) := by
  sorry

/-- **Such doses exist.** On the space of all sequences of doses, with the product of exponential laws of rate `θ0`, the
coordinates are independent and each passes `y ≥ 0` with chance `exp (−θ0 y)`: the premises of `one_series_decides` and
`exact_order` are not empty. -/
theorem exponential_doses_exist (θ0 : ℝ) (hθ0 : 0 < θ0) :
    (∀ t : ℕ, Measurable fun ω : ℕ → ℝ => ω t) ∧
    iIndepFun (fun (t : ℕ) (ω : ℕ → ℝ) => ω t) (Measure.infinitePi fun _ : ℕ => expMeasure θ0) ∧
    ∀ (t : ℕ) (y : ℝ), 0 ≤ y →
      (Measure.infinitePi fun _ : ℕ => expMeasure θ0).real {ω | y < ω t} = Real.exp (-(θ0 * y)) := by
  sorry

end Veil.RecoveringIII
