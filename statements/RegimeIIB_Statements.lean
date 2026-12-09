/-
veil: release 47, the recommended regime in Lean, part B (Section 10: the three lines). STATEMENTS, 9 December 2026.
Every proof here is `sorry`. The proof file `Veil/RegimeIIB.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
The second part of the release-47 work for Section 10 (the first is `Veil.RegimeII`). Proposition 10.18's removal
clause in its expectation form, on a `Veil.Process`: if removal ends a unit at its finding and every attempt of every
unit, from its entry on, meets the premise of Proposition 7.19 with rates `η_t`, `κ_t`, the chance that a unit present
and not yet removed ever harms within `T` rounds is at most `ρ̄ = max_t η_t/(η_t + κ_t)` times the expected number of
units that have entered by then, `E[N₀ + Σ_t B_t]` (`units_removal_bound`). It builds on
`Veil.GuaranteeStopped.guarantee_one_identity_per_deposit`, which bounds the same chance by `ρ` times a fixed count.
Proposition 10.21(b), the round step of the first inequality: with the units that keep their seats Poisson of mean
`x` and independent Poisson entries of mean `b`, the chance of a capture in the round is at most
`b·Pr(Poisson(x + b) ≥ m* − 1)` (`capture_round_le`), which at `x = (1 − τ)μ_t` is the term that
`Veil.ThreeLinesII.threshold_bound_assembled` sums (`capture_round_le_meanPresent`), so that the chances of a capture,
summed over the rounds, are at most `Σ_t b_t^{m*}/((m* − 1)!·τ^{m* − 1})` (`capture_sum_le`). That the count process has these
laws round by round (thinning and superposition applied to the process, and the independence of the survivors and
the entries) is not stated here.
Proposition 10.21(a), the law: with entries independent Poisson and summable means, and no seat ending before the
capture, the chance of a capture ever is `Pr(Poisson(Σ_t b_t) ≥ m* − N₀)` (`patient_capture_poisson`).
-/
import Veil.RegimeII
import Veil.GuaranteeStopped
import Veil.ThreeLinesII

open scoped BigOperators

namespace Veil.RegimeIIB

open Veil Veil.GuaranteeStopped

/-! ## Proposition 10.18: the removal clause, in expectation -/

section Units

variable {α : Type} [Fintype α]

/-- The chance, from history `h`, that the test `ent` (a unit has entered) holds at `h` or at some history within the
next `n` rounds: `1` if it holds at `h`, and otherwise the average over the next round's outcomes. -/
noncomputable def enterWithin (P : Process α) (ent : List α → Bool) : ℕ → List α → ℝ
  | 0, h => if ent h then 1 else 0
  | n + 1, h => if ent h then 1 else ∑ x, P.law h x * enterWithin P ent n (x :: h)

/-- The expectation, from history `h`, of a quantity `f` of histories read `n` rounds later. -/
noncomputable def expAt (P : Process α) (f : List α → ℝ) : ℕ → List α → ℝ
  | 0, h => f h
  | n + 1, h => ∑ x, P.law h x * expAt P f n (x :: h)

/-- (helper) A test that holds at `h` and stays true holds `n` rounds later with chance `1`. -/
theorem expAt_ind_of_ent (P : Process α) (ent : List α → Bool)
    (hmono : ∀ h x, ent h = true → ent (x :: h) = true) :
    ∀ n h, ent h = true → expAt P (fun h => if ent h then 1 else 0) n h = 1 := by
  sorry
/-- (helper) For a test that stays true once it holds, the chance that it holds within `n` rounds is the chance that it
holds `n` rounds later. -/
theorem enterWithin_eq_expAt (P : Process α) (ent : List α → Bool)
    (hmono : ∀ h x, ent h = true → ent (x :: h) = true) :
    ∀ n h, enterWithin P ent n h = expAt P (fun h => if ent h then 1 else 0) n h := by
  sorry

/-- (helper) The expectation of a finite sum is the sum of the expectations. -/
theorem expAt_sum {ι : Type} [Fintype ι] (P : Process α) (f : ι → List α → ℝ) :
    ∀ n h, ∑ c, expAt P (f c) n h = expAt P (fun h => ∑ c, f c h) n h := by
  sorry

/-- (helper) A test that never holds gives no harm. -/
theorem harmWithin_false (P : Process α) : ∀ n h, harmWithin P (fun _ _ => false) n h = 0 := by
  sorry

/-- (helper) A chain that harms only after the unit's entry, and from every history at which the unit has entered
harms with chance at most `ρ`, harms within `n` rounds with chance at most `ρ` times the chance that the unit enters
within them. -/
theorem harm_le_enter (P : Process α) (ent : List α → Bool) (k : List α → α → Bool) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hk : ∀ h x, ent h = false → k h x = false)
    (hent : ∀ h, Reach P h → ent h = true → ∀ n, harmWithin P k n h ≤ ρ) :
    ∀ n h, Reach P h → harmWithin P k n h ≤ ρ * enterWithin P ent n h := by
  sorry

/-- (helper) One unit's chain from its entry: if every attempt of the unit while it has entered and is not yet removed
meets the premise of Proposition 7.19 with rates `η_t ≥ 0`, `κ_t > 0` and `η_t/(η_t + κ_t) ≤ ρ`, then from every
reachable history at which it has entered it harms within `n` rounds, before its removal, with chance at most `ρ`. -/
theorem unit_chain_le (P : Process α) (ent : List α → Bool) (harm caught : List α → α → Bool) (η κ : ℕ → ℝ)
    (ρ : ℝ) (hη : ∀ t, 0 ≤ η t) (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ)
    (hratio : ∀ h, Reach P h → ent h = true → forfeited caught h = false →
      κ h.length * raceHarmNext P.law harm h ≤ η h.length * raceCatchNext P.law harm caught h) :
    ∀ h, Reach P h → ent h = true → ∀ n,
      harmWithin P (fun h x => ent h && !forfeited caught h && harm h x) n h ≤ ρ := by
  sorry

/-- **The removal clause of Proposition 10.18, in its expectation form (Section 10, Proposition 10.18).** Index the
units that may ever be present by a finite type `ι` (any finite bound suffices: units that never enter add nothing).
For the unit `c`, `ent c h` says that it has entered by history `h` (and once entered it stays counted), `harm c h x`
that it causes a harm in the round that extends `h` by `x`, and `caught c h x` that the round ends in a finding against
it, which removes it. Suppose that at every reachable history at which the unit has entered and is not yet removed,
its next attempt meets the premise of Proposition 7.19, `κ_t·H ≤ η_t·C`, given the whole past, the other units'
outcomes included, with `η_t ≥ 0`, `κ_t > 0` and `η_t/(η_t + κ_t) ≤ ρ` (so `ρ` may be `ρ̄ = max_t η_t/(η_t + κ_t)`).
Then the chance that within `T` rounds a unit present and not yet removed harms is at most `ρ` times the expected
number of units that have entered by round `T`: `ρ̄·E[N₀ + Σ_{t<T} B_t]`. -/
theorem units_removal_bound {ι : Type} [Fintype ι] (P : Process α) (ent : ι → List α → Bool)
    (harm caught : ι → List α → α → Bool) (η κ : ℕ → ℝ) (ρ : ℝ) (T : ℕ)
    (hmono : ∀ c h x, ent c h = true → ent c (x :: h) = true)
    (hη : ∀ t, 0 ≤ η t) (hκ : ∀ t, 0 < κ t) (hρ : ∀ t, η t / (η t + κ t) ≤ ρ)
    (hratio : ∀ c h, Reach P h → ent c h = true → forfeited (caught c) h = false →
      κ h.length * raceHarmNext P.law (harm c) h ≤ η h.length * raceCatchNext P.law (harm c) (caught c) h) :
    harmWithin P (fun h x => decide (∃ c, ent c h = true ∧ forfeited (caught c) h = false ∧ harm c h x = true))
        T [] ≤
      ρ * expAt P (fun h => ((Finset.univ.filter fun c => ent c h = true).card : ℝ)) T [] := by
  sorry

end Units

/-! ## Proposition 10.21(b): the round step of the first inequality -/

open Veil.ThreeLinesII

/-- (helper) A Poisson chance is nonnegative for a nonnegative mean. -/
theorem poi_nonneg (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : 0 ≤ poi x k := by
  sorry

/-- (helper) The Poisson tail `Pr(Poisson(x) ≥ n) = Σ_i P(x)(n + i)` is one less the chances below `n`. -/
theorem poi_tail_eq (x : ℝ) (n : ℕ) : ∑' i, poi x (n + i) = 1 - ∑ k ∈ Finset.range n, poi x k := by
  sorry

/-- (helper) The Poisson tail lies in `[0, 1]`. -/
theorem poi_tail_mem (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ ∑' i, poi x (n + i) ∧ ∑' i, poi x (n + i) ≤ 1 := by
  sorry

/-- (helper) The size-bias step: `P(b)(j + 1) ≤ b·P(b)(j)`. -/
theorem poi_succ_le (b : ℝ) (hb : 0 ≤ b) (j : ℕ) : poi b (j + 1) ≤ b * poi b j := by
  sorry

/-- (helper) The finite double sum over `j + k < n`, read along the diagonals. -/
theorem diag_sum (f : ℕ → ℕ → ℝ) :
    ∀ n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (n - j), f j k =
      ∑ s ∈ Finset.range n, ∑ j ∈ Finset.range (s + 1), f j (s - j) := by
  sorry

/-- (helper) Mixing the tail of `Poisson(x)` over the shift of an independent `Poisson(b)` gives the tail of
`Poisson(x + b)`: `Σ_j P(b)(j)·Pr(Poisson(x) ≥ n − j) = Pr(Poisson(x + b) ≥ n)` (superposition). -/
theorem poi_mix_tail (x b : ℝ) (n : ℕ) :
    HasSum (fun j => poi b j * ∑' i, poi x (n - j + i)) (∑' i, poi (x + b) (n + i)) := by
  sorry

/-- **Proposition 10.21(b), the round step of the first inequality.** In a round, let the units present before it that
keep their seats number `X`, Poisson of mean `x ≥ 0`, and let the entries `B` be Poisson of mean `b ≥ 0`, independent
of `X`. A capture in the round needs `B ≥ 1` and `X + B ≥ m*`; its chance,
`Σ_{j ≥ 1} Pr(B = j)·Pr(X ≥ m* − j)`, is at most `b·Pr(Poisson(x + b) ≥ m* − 1)`: the size-bias step
`Pr(B = j + 1) ≤ b·Pr(B = j)`, then superposition. -/
theorem capture_round_le (x b : ℝ) (hx : 0 ≤ x) (hb : 0 ≤ b) (m : ℕ) :
    ∑' j, poi b (j + 1) * ∑' i, poi x (m - (j + 1) + i) ≤ b * ∑' i, poi (x + b) (m - 1 + i) := by
  sorry

/-- **The round step at the count's mean (Proposition 10.21(b)).** With seats that end with chance `τ` a round and
entries of means `b_t ≥ 0`, let the units that keep their seats into round `t` be Poisson of mean `(1 − τ)·μ_t`
(`μ_t = Veil.ThreeLines.meanPresent τ b t`) and the entries Poisson of mean `b_t`, independent. Then the chance of a
capture in round `t` is at most `b_t·Pr(Poisson(μ_{t+1}) ≥ m* − 1)`, the term whose sum over the rounds
`Veil.ThreeLinesII.threshold_bound_assembled` bounds. -/
theorem capture_round_le_meanPresent (τ : ℝ) (hτ1 : τ ≤ 1) (b : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t) (m t : ℕ) :
    ∑' j, poi (b t) (j + 1) * ∑' i, poi ((1 - τ) * Veil.ThreeLines.meanPresent τ b t) (m - (j + 1) + i) ≤
      b t * ∑' i, poi (Veil.ThreeLines.meanPresent τ b (t + 1)) (m - 1 + i) := by
  sorry

/-- **The first inequality of Proposition 10.21(b) with the second, round by round and summed (Proposition 10.21(b)).**
With the laws of `capture_round_le_meanPresent` in every round, `τ ∈ (0, 1]`, entries of means `b_t ≥ 0` and
`m* ≥ 1`, the chances of a capture in rounds `0, …, T − 1`, summed, are at most
`Σ_{t<T} b_t^{m*}/((m* − 1)!·τ^{m* − 1})`. -/
theorem capture_sum_le (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (b : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t) (m : ℕ) (hm : 1 ≤ m)
    (T : ℕ) :
    ∑ t ∈ Finset.range T,
        ∑' j, poi (b t) (j + 1) * ∑' i, poi ((1 - τ) * Veil.ThreeLines.meanPresent τ b t) (m - (j + 1) + i) ≤
      (∑ t ∈ Finset.range T, b t ^ m) / ((m - 1).factorial * τ ^ (m - 1)) := by
  sorry

/-! ## Proposition 10.21(a): the law of a patient coalition's capture -/

section Patient

open MeasureTheory Filter Topology
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- (helper) Partial sums of independent Poisson counts: `B_0 + ⋯ + B_T` is Poisson with mean `b_0 + ⋯ + b_T`. -/
theorem partial_sum_hasLaw (P : Measure Ω) (B : ℕ → Ω → ℕ) (b : ℕ → ℝ≥0) (hind : ProbabilityTheory.iIndepFun B P)
    (hmeas : ∀ t, Measurable (B t)) (hlaw : ∀ t, ProbabilityTheory.HasLaw (B t) (ProbabilityTheory.poissonMeasure (b t)) P) :
    ∀ T, ProbabilityTheory.HasLaw (∑ t ∈ Finset.range (T + 1), B t)
      (ProbabilityTheory.poissonMeasure (∑ t ∈ Finset.range (T + 1), b t)) P := by
  sorry

/-- **The law of a patient coalition's capture (Proposition 10.21(a)).** Let no unit's seats end before the capture,
let `N₀ < m*` units be present at the start, and let the entries `B_t` be independent, Poisson of means `b_t` with
`Σ_t b_t < ∞`. Then the chance that the function is ever captured, that `N₀ + Σ_{t<T} B_t ≥ m*` for some `T`, is
`Pr(Poisson(Σ_t b_t) ≥ m* − N₀)`. -/
theorem patient_capture_poisson (P : Measure Ω) [IsProbabilityMeasure P] (B : ℕ → Ω → ℕ) (b : ℕ → ℝ≥0)
    (hind : ProbabilityTheory.iIndepFun B P) (hmeas : ∀ t, Measurable (B t))
    (hlaw : ∀ t, ProbabilityTheory.HasLaw (B t) (ProbabilityTheory.poissonMeasure (b t)) P) (hb : Summable b)
    (N₀ m : ℕ) (hN : N₀ < m) :
    P.real {ω | ∃ T, m ≤ N₀ + ∑ t ∈ Finset.range T, B t ω} = ∑' i, poi (∑' t, (b t : ℝ)) (m - N₀ + i) := by
  sorry

end Patient

end Veil.RegimeIIB
