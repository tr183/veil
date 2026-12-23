/-
veil: release 57, statements of Section S9.11 on what lasts: parts that wear out, chances that depend on the past, the
outside, rows judged at their worst, and what size can bound. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/WearOut.lean` repeats every statement word for word.
Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.GrowingLevel
import Veil.JoinedLaw
import Veil.JointDraws
import Veil.Review5
import Veil.StockRest

/-!
# Veil.WearOut: what wears out, what the past decides, and what size can bound

Statements of Section S9.11 of the supplement. `μ` is the chance; `F t` is what is known before round (or period) `t`;
`μ⟦A|F t⟧` is the chance of `A` given that. Rounds count from `0`, so the text's period `t ≥ 1` is `t + 1` here.

1. Parts that wear out (after "How long the structure holds"). `Parts`: in period `t` the `N t` parts fail
   independently given the past. `kl θ p` is the relative entropy of two coins. `share_given`: Chernoff's bound given
   the past. (a) `wear_out_le`, `wear_out_schedule`; (b) `few_parts_fail`; (c) `strikes_fail`. The counts of
   operators: `worked_operators`.
2. Rows judged at their worst (after "Judged rows at their worst"): `worst_row_ledger`.
3. Chances that depend on the past (after Proposition 11.13). `Q` is a law of the histories drawn round by round given
   no harm (`DrawnFree`); where a harm is certain there is no such law, and `Q` may be anything there.
   `no_harm_two_ways`, `never_exact`, `not_certain_iff`; `mean_over_free` for `p t` on any space; `tolerance_iff`,
   `tolerance_enough`, `tolerance_needs`; `selection_example`.
4. The outside (after Proposition 11.13): `outside_bound`; `closing_same_draws` and `closing_same_chances`, two
   readings of "if the outside's chances stay as they are"; `outside_reach`.
5. What size can bound (after "What size can bound"). `x` is the text's `x*`, `ν` its `ν̄`. (a) `size_potency`; (b)
   `size_ledger`; (c) `size_attained`; (d) `set_off_total`; (e) `grows_past`, `geometric_root`, and
   `geometric_survives`, for a branching process built from the numbers that the pieces set off (`Branching`, `gen`;
   one exists for every law, `branching_exists`).
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Veil.WearOut

open JointDraws (IndepGiven HarmChance noneBefore)

/-! ### 1. Parts that wear out (after "How long the structure holds") -/

section Parts

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (definition) The relative entropy of two coins, with chances `θ` and `p`. -/
noncomputable def kl (θ p : ℝ) : ℝ := θ * Real.log (θ / p) + (1 - θ) * Real.log ((1 - θ) / (1 - p))

/-- (helper) It is positive for `0 < p < θ ≤ 1`. -/
theorem kl_pos (θ p : ℝ) (hp : 0 < p) (hpθ : p < θ) (hθ : θ ≤ 1) : 0 < kl θ p := by
  sorry

/-- (definition) How many of the parts fail. -/
noncomputable def failed {Ω ι : Type*} [Fintype ι] (A : ι → Set Ω) (ω : Ω) : ℝ :=
  ∑ i, (A i).indicator (fun _ => 1) ω

/-- (helper) As many as there are fail exactly when all do. -/
theorem all_of_failed {Ω ι : Type*} [Fintype ι] (A : ι → Set Ω) (ω : Ω) :
    (Fintype.card ι : ℝ) ≤ failed A ω ↔ ∀ i, ω ∈ A i := by
  sorry

/-- (helper) The best factor in Chernoff's bound, and the value it gives. -/
theorem tilt (θ p : ℝ) (hp : 0 < p) (hpθ : p < θ) (hθ : θ < 1) (n : ℕ) :
    1 ≤ θ * (1 - p) / (p * (1 - θ)) ∧
      (1 + (θ * (1 - p) / (p * (1 - θ)) - 1) * p) ^ n / (θ * (1 - p) / (p * (1 - θ))) ^ (θ * n) =
        Real.exp (-(n * kl θ p)) := by
  sorry

/-- **Chernoff's bound, given the past (in the proof of (a), on parts that wear out).** Parts that fail independently
given the past, each with chance at most `p`, fail in a share of at least `θ > p` with chance at most
`exp (−n kl(θ, p))`, given the past. Their chances may differ and may depend on the past. -/
theorem share_given {Ω ι : Type*} [Fintype ι] {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hind : IndepGiven m A μ) (p θ : ℝ) (hp : 0 < p)
    (hpθ : p < θ) (hθ : θ ≤ 1) (hle : ∀ i, ∀ᵐ ω ∂μ, (μ⟦A i|m⟧) ω ≤ p) :
    ∀ᵐ ω ∂μ, (μ⟦{ω | θ * Fintype.card ι ≤ failed A ω}|m⟧) ω ≤ Real.exp (-(Fintype.card ι * kl θ p)) := by
  sorry

/-- (definition) In period `t` the structure has `N t` parts. `A t i` is that part `i` fails in it, which is known
after the period; given what is known before the period the failures are independent. All parts are replaced at its
end, so nothing carries over but what is known. -/
structure Parts (μ : Measure Ω) (F : Filtration ℕ mΩ) (N : ℕ → ℕ) (A : (t : ℕ) → Fin (N t) → Set Ω) : Prop where
  known : ∀ t i, MeasurableSet[F (t + 1)] (A t i)
  indep : ∀ t, IndepGiven (F t) (A t) μ

/-- (helper) A bound given the past is a bound. -/
theorem chance_le_of_given {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) (E : Set Ω) (hE : MeasurableSet E) (c : ℝ) (h : ∀ᵐ ω ∂μ, (μ⟦E|m⟧) ω ≤ c) :
    μ E ≤ ENNReal.ofReal c := by
  sorry

/-- **Parts that wear out, (a): the chance of ever failing.** In period `t` a common cause, `C t`, strikes with chance
at most `c t` given the past; the parts fail independently given the past, each with chance at most `p`; and apart
from the common cause the structure fails, `S t`, only if at least the share `θ > p` of them do. Then it ever fails
with chance at most `∑ c t + ∑ exp (−N t kl(θ, p))`. -/
theorem wear_out_le [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (N : ℕ → ℕ) (A : (t : ℕ) → Fin (N t) → Set Ω)
    (hA : Parts μ F N A) (C S : ℕ → Set Ω) (hC : ∀ t, MeasurableSet (C t)) (p θ : ℝ) (hp : 0 < p) (hpθ : p < θ)
    (hθ : θ ≤ 1) (hle : ∀ t i, ∀ᵐ ω ∂μ, (μ⟦A t i|F t⟧) ω ≤ p) (c : ℕ → ℝ) (hc : ∀ t, ∀ᵐ ω ∂μ, (μ⟦C t|F t⟧) ω ≤ c t)
    (hS : ∀ t, S t ⊆ C t ∪ {ω | θ * N t ≤ failed (A t) ω}) :
    μ (⋃ t, S t) ≤ ∑' t, ENNReal.ofReal (c t) + ∑' t, ENNReal.ofReal (Real.exp (-(N t * kl θ p))) := by
  sorry

/-- (helper) `∑ ε / (t (t + 1)) = ε`, over `t ≥ 1`. -/
theorem split_allowance (ε : ℝ) (hε : 0 ≤ ε) :
    ∑' t : ℕ, ENNReal.ofReal (ε / ((t + 1) * (t + 2))) = ENNReal.ofReal ε := by
  sorry

/-- **Parts that wear out, (a): numbers that suffice for all time.** With `N t ≥ ln((t + 1)(t + 2) / ε') / kl(θ, p)`
parts in period `t`, which grows like `ln t`, the structure ever fails with chance at most `∑ c t + ε'`. (Periods
count from `0`; the text's `t (t + 1)` counts them from `1`.) -/
theorem wear_out_schedule [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (N : ℕ → ℕ)
    (A : (t : ℕ) → Fin (N t) → Set Ω) (hA : Parts μ F N A) (C S : ℕ → Set Ω) (hC : ∀ t, MeasurableSet (C t))
    (p θ : ℝ) (hp : 0 < p) (hpθ : p < θ) (hθ : θ ≤ 1) (hle : ∀ t i, ∀ᵐ ω ∂μ, (μ⟦A t i|F t⟧) ω ≤ p) (c : ℕ → ℝ)
    (hc : ∀ t, ∀ᵐ ω ∂μ, (μ⟦C t|F t⟧) ω ≤ c t) (hS : ∀ t, S t ⊆ C t ∪ {ω | θ * N t ≤ failed (A t) ω}) (ε : ℝ)
    (hε : 0 < ε) (hN : ∀ t : ℕ, Real.log ((t + 1) * (t + 2) / ε) / kl θ p ≤ N t) :
    μ (⋃ t, S t) ≤ ∑' t, ENNReal.ofReal (c t) + ENNReal.ofReal ε := by
  sorry

/-- **Parts that wear out, (c): a common cause.** If the common cause strikes with chance at least `c t` given every
past, and the `c t` have an infinite sum, the structure almost surely fails, and in infinitely many periods if it is
rebuilt each time, whatever the number of parts. -/
theorem strikes_fail [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (C S : ℕ → Set Ω)
    (hC : ∀ t, MeasurableSet[F (t + 1)] (C t)) (hCS : ∀ t, C t ⊆ S t) (c : ℕ → ℝ) (hc0 : ∀ t, 0 ≤ c t)
    (hc : ∀ t, ∀ᵐ ω ∂μ, c t ≤ (μ⟦C t|F t⟧) ω) (hsum : ¬ Summable c) : ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, ω ∈ S t := by
  sorry

/-- **Parts that wear out, (b): too few parts.** If given the past the parts fail independently, each with chance at
least `p > 0`, and the structure fails when all do, it almost surely fails, in infinitely many periods, if `N t ≤ B`
for all `t`, or if `N t ≤ c ln t` from some period on with `c ln(1/p) ≤ 1`. -/
theorem few_parts_fail [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (N : ℕ → ℕ)
    (A : (t : ℕ) → Fin (N t) → Set Ω) (hA : Parts μ F N A) (S : ℕ → Set Ω) (hS : ∀ t, ⋂ i, A t i ⊆ S t) (p : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1) (hge : ∀ t i, ∀ᵐ ω ∂μ, p ≤ (μ⟦A t i|F t⟧) ω)
    (hN : (∃ B : ℕ, ∀ t, N t ≤ B) ∨ ∃ c : ℝ, c * Real.log (1 / p) ≤ 1 ∧ ∀ᶠ t : ℕ in atTop, N t ≤ c * Real.log t) :
    ∀ᵐ ω ∂μ, ∃ᶠ t in atTop, ω ∈ S t := by
  sorry

end Parts

section Operators
/-- (definition) The chance that at least a third of `n` operators fail, each apart with chance `0.067`, as a whole
number over `1000 ^ n`. -/
def thirdFail (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), if n ≤ 3 * k then n.factorial / (k.factorial * (n - k).factorial) * 67 ^ k * 933 ^ (n - k) else 0

/-- (helper) It is that chance: the number that fail has Mathlib's law `binomial n p`. -/
theorem third_fail_chance (p : unitInterval) (hp : (p : ℝ) = 67 / 1000) (n : ℕ) :
    (binomial n p).real {k | n ≤ 3 * k} = thirdFail n / 1000 ^ n := by
  sorry

/-- **The counts of operators (after "How long the structure holds", on parts that wear out).** At `θ = 1/3`,
`p = 0.067` and `ε' = 1/2000`: with `22`, `34`, `46`, `76` and `106` operators in years `1`, `10`, `100`, `10 ^ 4` and
`10 ^ 6`, the chance that a third or more of them fail in year `t` is at most `ε' / (t (t + 1))`, and with one
operator fewer it is above that. -/
theorem worked_operators (p : unitInterval) (hp : (p : ℝ) = 67 / 1000) :
    ∀ q ∈ ([(1, 22), (10, 34), (100, 46), (10 ^ 4, 76), (10 ^ 6, 106)] : List (ℕ × ℕ)),
      (binomial q.2 p).real {k | q.2 ≤ 3 * k} ≤ 1 / 2000 / (q.1 * (q.1 + 1)) ∧
        1 / 2000 / (q.1 * (q.1 + 1)) < (binomial (q.2 - 1) p).real {k | q.2 - 1 ≤ 3 * k} := by
  sorry
end Operators

/-! ### 2. Rows judged at their worst -/

section Ledger
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
/-- **Judged rows at their worst: no certificate is used.** `γ` is a potency read at the scale of everything that a
round admits. While the structure holds (off the event `B`, of chance at most `δ`), a round that admits the exposure
`E t` harms with chance at most `γ E t`, given what the bottleneck has observed. If the charges `γ E t` sum to at most
`L` on every path, a severe harm ever comes with chance at most `L + δ`. -/
theorem worst_row_ledger [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H : ℕ → Set Ω)
    (hH : ∀ t, MeasurableSet (H t)) (B : Set Ω) (hB : MeasurableSet B) (δ : ℝ) (hδ : μ.real B ≤ δ) (γ : ℝ)
    (E : ℕ → Ω → ℝ) (hround : ∀ t, ∀ᵐ ω ∂μ, (μ⟦H t \ B|F t⟧) ω ≤ γ * E t ω) (L : ℝ)
    (hL : ∀ᵐ ω ∂μ, ∀ T, ∑ t ∈ range T, γ * E t ω ≤ L) : μ.real (⋃ t, H t) ≤ L + δ := by
  sorry
end Ledger

/-! ### 3. Chances that depend on the past (after Proposition 11.13) -/

section ExactLaw

open JoinedLaw

variable {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)] (κ : (n : ℕ) → Kernel (Past E n) (E (n + 1)))
  [∀ n, IsMarkovKernel (κ n)] (H : (n : ℕ) → Set (Past E n × E (n + 1)))

/-- (definition) `Q` draws every round as before, but given no harm in it, wherever a harm is not certain. After a
history that makes the harm certain there is no such law, and `Q` may draw anything. -/
def DrawnFree (Q : (n : ℕ) → Kernel (Past E n) (E (n + 1))) : Prop :=
  ∀ n z, harmChance κ H n z < 1 → Q n z = ProbabilityTheory.cond (κ n z) {y | (z, y) ∉ H n}

/-- (helper) There is such a `Q`, for every law of the rounds. -/
theorem drawnFree_exists (hH : ∀ n, MeasurableSet (H n)) :
    ∃ Q : (n : ℕ) → Kernel (Past E n) (E (n + 1)), (∀ n, IsMarkovKernel (Q n)) ∧ DrawnFree κ H Q := by
  sorry

variable (Q : (n : ℕ) → Kernel (Past E n) (E (n + 1)))

/-- (helper) One round under `Q`, times the chance of no harm in it, is that round on the harmless outcomes. -/
theorem free_lintegral (hH : ∀ n, MeasurableSet (H n)) (hQ : DrawnFree κ H Q) (n : ℕ) (z : Past E n)
    (g : E (n + 1) → ℝ≥0∞) :
    (1 - harmChance κ H n z) * ∫⁻ y, g y ∂(Q n z) = ∫⁻ y in {y | (z, y) ∉ H n}, g y ∂(κ n z) := by
  sorry

variable [∀ n, IsMarkovKernel (Q n)]

/-- (helper) The change of law up to round `T`. -/
theorem free_change_of_law (hH : ∀ n, MeasurableSet (H n)) (hQ : DrawnFree κ H Q) (x₀ : Past E 0) :
    ∀ (T : ℕ) (f : Past E T → ℝ≥0∞), Measurable f →
      ∫⁻ ω, (quiet H T).indicator f (past T ω) ∂(Kernel.traj κ 0 x₀)
        = ∫⁻ ω, survival κ H T (past T ω) * f (past T ω) ∂(Kernel.traj Q 0 x₀) := by
  sorry

/-- (definition) The harm comes in round `n`: what the round brings is, after the past, one of the pairs in `H n`. -/
def harmAt (n : ℕ) : Set ((n : ℕ) → E n) := {ω | (past n ω, ω (n + 1)) ∈ H n}

omit [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (Q n)] in
/-- (helper) The harm of a round is an event. -/
theorem harmAt_meas (hH : ∀ n, MeasurableSet (H n)) (n : ℕ) : MeasurableSet (harmAt H n) := by
  sorry

/-- **No harm in `T` rounds, two ways (after Proposition 11.13).** Rounds are drawn from laws `κ` that depend on the
whole past in any way. `h t` (`harmChance`) is the chance of a harm in round `t` given the history, `Q` the law of the
histories drawn given no harm, and `p t` the chance of a harm in round `t` given none before. Then the chance of no
harm in `T` rounds is the mean of `∏ (1 − h t)` under `Q`, and it is `∏ (1 − p t)`; and `p t` is the mean of `h t`
over the histories still free of harm (the last line, multiplied by their chance). `h t = 1` is allowed. -/
theorem no_harm_two_ways (hH : ∀ n, MeasurableSet (H n)) (hQ : DrawnFree κ H Q) (x₀ : Past E 0) (p : ℕ → ℝ)
    (hp : HarmChance (Kernel.traj κ 0 x₀) (harmAt H) p) (T : ℕ) :
    Kernel.traj κ 0 x₀ (noneBefore (harmAt H) T)
        = ∫⁻ ω, ∏ n ∈ range T, (1 - harmChance κ H n (past n ω)) ∂(Kernel.traj Q 0 x₀) ∧
      (Kernel.traj κ 0 x₀).real (noneBefore (harmAt H) T) = ∏ t ∈ range T, (1 - p t) ∧
      ENNReal.ofReal (p T) * Kernel.traj κ 0 x₀ (noneBefore (harmAt H) T)
        = ∫⁻ ω in noneBefore (harmAt H) T, harmChance κ H T (past T ω) ∂(Kernel.traj κ 0 x₀) := by
  sorry

/-- **No harm ever (after Proposition 11.13).** Its chance is the mean, under `Q`, of the infinite product of the
`1 − h t`. -/
theorem never_exact (hH : ∀ n, MeasurableSet (H n)) (hQ : DrawnFree κ H Q) (x₀ : Past E 0) :
    Kernel.traj κ 0 x₀ {ω | ∀ n, ω ∉ harmAt H n}
      = ∫⁻ ω, ⨅ T, ∏ n ∈ range T, (1 - harmChance κ H n (past n ω)) ∂(Kernel.traj Q 0 x₀) := by
  sorry

/-- **When a harm is not certain (after Proposition 11.13).** Exactly when, with positive chance under `Q`, the `h t`
have a finite sum and every one is below one. (`JoinedLaw.harm_certain_iff` had the case in which no history makes a
harm certain.) -/
theorem not_certain_iff (hH : ∀ n, MeasurableSet (H n)) (hQ : DrawnFree κ H Q) (x₀ : Past E 0) :
    (¬ ∀ᵐ ω ∂(Kernel.traj κ 0 x₀), ∃ n, ω ∈ harmAt H n) ↔
      0 < Kernel.traj Q 0 x₀ {ω | ∑' n, harmChance κ H n (past n ω) ≠ ⊤ ∧ ∀ n, harmChance κ H n (past n ω) < 1} := by
  sorry

end ExactLaw

section Rounds

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) A conditional chance as a quotient. -/
theorem cond_real [IsProbabilityMeasure μ] (J E : Set Ω) (hJ : MeasurableSet J) :
    (μ[|J]).real E = (μ.real J)⁻¹ * μ.real (J ∩ E) := by
  sorry

/-- (helper) That no harm has come is known at the time. -/
theorem none_known (F : Filtration ℕ mΩ) (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (t : ℕ) :
    MeasurableSet[F t] (noneBefore H t) := by
  sorry

/-- **`p t` is the mean of the chances over the histories still free of harm (after Proposition 11.13),** on any
probability space: the chance of a harm in round `t` given none before is the mean of its chance given what is known,
over what is still free of harm. -/
theorem mean_over_free [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (H : ℕ → Set Ω)
    (hH : ∀ t, MeasurableSet[F (t + 1)] (H t)) (t : ℕ) :
    (μ[|noneBefore H t]).real (H t) = ∫ ω, (μ⟦H t|F t⟧) ω ∂μ[|noneBefore H t] := by
  sorry

/-- (helper) A bound on the chance ever, by the chances of no harm in `T` rounds. -/
theorem ever_le_iff [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (ε : ℝ) :
    μ.real (⋃ t, H t) ≤ ε ↔ ∀ T, 1 - ε ≤ μ.real (noneBefore H T) := by
  sorry

/-- **What keeps the chance ever within `ε < 1` (after Proposition 11.13).** With `p t` the chance of a harm in round
`t` given none before, it is needed and enough that `∑ −ln(1 − p t) ≤ −ln(1 − ε)`, every `p t` being below one. The
sum is of terms at least `0`, and is stated by its partial sums. -/
theorem tolerance_iff [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (hp1 : ∀ t, p t ≤ 1) (ε : ℝ) (hε : ε < 1) :
    μ.real (⋃ t, H t) ≤ ε ↔
      (∀ t, p t < 1) ∧ ∀ T, ∑ t ∈ range T, -Real.log (1 - p t) ≤ -Real.log (1 - ε) := by
  sorry

/-- **Enough: `∑ p t ≤ ε` (after Proposition 11.13).** -/
theorem tolerance_enough [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (hp0 : ∀ t, 0 ≤ p t) (hp1 : ∀ t, p t ≤ 1) (ε : ℝ) (h : ∀ T, ∑ t ∈ range T, p t ≤ ε) :
    μ.real (⋃ t, H t) ≤ ε := by
  sorry

/-- **Needed: `∑ p t ≤ −ln(1 − ε)` (after Proposition 11.13).** -/
theorem tolerance_needs [IsProbabilityMeasure μ] (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (p : ℕ → ℝ)
    (hp : HarmChance μ H p) (hp1 : ∀ t, p t ≤ 1) (ε : ℝ) (hε : ε < 1) (h : μ.real (⋃ t, H t) ≤ ε) (T : ℕ) :
    ∑ t ∈ range T, p t ≤ -Real.log (1 - ε) := by
  sorry

/-- (helper) One term: it is `−ln(1 − p)` less about half of `p ^ 2`, which telescopes too. -/
theorem selection_term (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 1 / 100 * x / (1 + x) ∧
      -Real.log (1 - 1 / 100 * x / (1 + x)) = Real.log (1 + x) - Real.log (1 + 99 / 100 * x) ∧
      -Real.log (1 - 1 / 100 * x / (1 + x)) - (-Real.log (1 - 1 / 100 * x / (1 + x)) -
        (1 / (1 + 99 / 100 * x) - 1 / (1 + x))) / 194 ≤ 1 / 100 * x / (1 + x) ∧
      1 / 100 * x / (1 + x) ≤ -Real.log (1 - 1 / 100 * x / (1 + x)) - (-Real.log (1 - 1 / 100 * x / (1 + x)) -
        (1 / (1 + 99 / 100 * x) - 1 / (1 + x))) / 206 := by
  sorry

/-- (helper) A telescoping sum along `(99/100) ^ t`. -/
theorem falls_away (g : ℝ → ℝ) (hg : ContinuousAt g 0)
    (hmono : ∀ t : ℕ, g ((99 / 100) ^ (t + 1)) ≤ g ((99 / 100) ^ t)) :
    HasSum (fun t : ℕ => g ((99 / 100) ^ t) - g ((99 / 100) ^ (t + 1))) (g 1 - g 0) := by
  sorry

/-- **The chances can fall by selection alone (after Proposition 11.13).** Half of all worlds, `W`, harm in each round
with chance `1/100` given none before, and the others never. Then `p t = (1/100) r ^ t / (1 + r ^ t)` with
`r = 99/100`; the `−ln(1 − p t)` sum to `ln 2`; the `p t` sum to `0.692`, up to rounding; and a harm comes with chance
`1/2`, though in no world has the chance of a round fallen. -/
theorem selection_example [IsProbabilityMeasure μ] (W : Set Ω) (hW : MeasurableSet W) (hW2 : μ.real W = 1 / 2)
    (H : ℕ → Set Ω) (hH : ∀ t, MeasurableSet (H t)) (hsafe : ∀ t, H t ⊆ W)
    (hrate : ∀ t, (μ[|W ∩ noneBefore H t]).real (H t) = 1 / 100) (p : ℕ → ℝ) (hp : HarmChance μ H p) :
    (∀ t, p t = 1 / 100 * (99 / 100) ^ t / (1 + (99 / 100) ^ t)) ∧
      HasSum (fun t => -Real.log (1 - p t)) (Real.log 2) ∧ (∃ s, HasSum p s ∧ 0.6921 < s ∧ s < 0.6923) ∧
      μ.real (⋃ t, H t) = 1 / 2 := by
  sorry

/-! ### 4. The outside (after Proposition 11.13) -/

/-- **The outside bounds every regime (after Proposition 11.13).** `O t` is a harm by outside routes in round `t` and
`I t` one by the inside. If, given every history free of harm, the outside harms in round `t` with chance at least
`l t`, no harm comes in `T` rounds, by any route, with chance at most `∏ (1 − l t)`. Nothing is asked of the inside.
-/
theorem outside_bound [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (O I : ℕ → Set Ω)
    (hO : ∀ t, MeasurableSet[F (t + 1)] (O t)) (hI : ∀ t, MeasurableSet[F (t + 1)] (I t)) (l : ℕ → ℝ)
    (hl : ∀ t, l t ≤ 1)
    (h : ∀ t, ∀ᵐ ω ∂μ, ω ∈ noneBefore (fun s => O s ∪ I s) t → l t ≤ (μ⟦O t|F t⟧) ω) (T : ℕ) :
    μ.real (noneBefore (fun s => O s ∪ I s) T) ≤ ∏ t ∈ range T, (1 - l t) := by
  sorry

/-- (definition) Within `T` rounds the inside harms first: in a round before which no harm came, and in which the
outside brings none. -/
def insideFirst (O I : ℕ → Set Ω) (T : ℕ) : Set Ω :=
  {ω | ∃ t < T, ω ∈ noneBefore (fun s => O s ∪ I s) t ∧ ω ∈ I t ∧ ω ∉ O t}

/-- **What closing the inside can add, on the same draws (after Proposition 11.13).** If the outside's harms are those
it brings with the inside open, no harm comes in `T` rounds with the inside closed with chance at most that of no harm
with it open, plus the chance that the inside harms first. -/
theorem closing_same_draws [IsProbabilityMeasure μ] (O I : ℕ → Set Ω) (T : ℕ) :
    μ.real (noneBefore O T) ≤ μ.real (noneBefore (fun s => O s ∪ I s) T) + μ.real (insideFirst O I T) := by
  sorry

/-- **What closing the inside can add, with the same chances (after Proposition 11.13).** `μ` is the world with the
inside open and `ν` that with it closed; they may be different spaces. If in each round, given no harm before, the
outside harms with the same chance in both, the bound of `closing_same_draws` holds. -/
theorem closing_same_chances [IsProbabilityMeasure μ] {Ω' : Type*} [MeasurableSpace Ω'] (ν : Measure Ω')
    [IsProbabilityMeasure ν] (O I : ℕ → Set Ω) (O' : ℕ → Set Ω') (hO : ∀ t, MeasurableSet (O t))
    (hI : ∀ t, MeasurableSet (I t)) (hO' : ∀ t, MeasurableSet (O' t))
    (hsame : ∀ t, μ (noneBefore (fun s => O s ∪ I s) t) ≠ 0 → ν (noneBefore O' t) ≠ 0 →
      (μ[|noneBefore (fun s => O s ∪ I s) t]).real (O t) = (ν[|noneBefore O' t]).real (O' t)) (T : ℕ) :
    ν.real (noneBefore O' T) ≤ μ.real (noneBefore (fun s => O s ∪ I s) T) + μ.real (insideFirst O I T) := by
  sorry

/-- **When the outside leaves a positive chance of no harm (after Proposition 11.13, with the model of Proposition
11.12).** The uncovered compute `c t` at the efficiency `E t` reaches the capability `K t` when `c t E t ≥ K t`; then
the round harms, given none before, with chance `q t < 1`, and otherwise with chance `0`. No harm ever has a positive
chance exactly when the `q t` of the rounds that reach it have a finite sum. -/
theorem outside_reach [IsProbabilityMeasure μ] (O : ℕ → Set Ω) (hO : ∀ t, MeasurableSet (O t)) (c E K q : ℕ → ℝ)
    (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t < 1) (hp : HarmChance μ O fun t => if K t ≤ c t * E t then q t else 0) :
    0 < μ.real (⋃ t, O t)ᶜ ↔ Summable fun t => if K t ≤ c t * E t then q t else 0 := by
  sorry

end Rounds

/-! ### 5. What size can bound -/

section Size

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (helper) A sum of countably many measurable amounts is measurable. -/
theorem tsum_meas {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (f : ι → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    Measurable fun ω => ∑' i, f i ω := by
  sorry

/-- (helper) Markov's inequality: a harm that needs the amount `V` to be at least `x` has chance at most `E[V] / x`.
-/
theorem amount_reaches (V : Ω → ℝ≥0∞) (hV : AEMeasurable V μ) (x : ℝ≥0) (hx : 0 < x) (harm : Set Ω)
    (hharm : ∀ᵐ ω ∂μ, ω ∈ harm → x ≤ V ω) : μ harm ≤ (∫⁻ ω, V ω ∂μ) / x := by
  sorry

/-- **What size can bound, (a).** `z` units escape together, nothing else does, and `P z` is then the law of what
happens, with `W` all that they bring about. If that is at most `ν z` on average, the harm, that `W` reaches `x`, has
chance at most `ν z / x`; so `γ* ≤ ν / x` in Proposition 11.3, at every scale `Zb`. -/
theorem size_potency (P : ℝ → Measure Ω) (W : Ω → ℝ≥0∞) (hW : Measurable W) (ν x : ℝ≥0) (hx : 0 < x) (Zb : ℝ)
    (hmean : ∀ z, 0 < z → z ≤ Zb → ∫⁻ ω, W ω ∂(P z) ≤ ν * ENNReal.ofReal z) :
    (∀ z, 0 < z → z ≤ Zb → (P z).real {ω | x ≤ W ω} ≤ ν / x * z) ∧
      Review5.gammaStar (fun z => (P z).real {ω | x ≤ W ω}) Zb ≤ ν / x := by
  sorry

/-- **What size can bound, (b).** `hold t` is that every certificate has held up to round `t`, `y t` the exposure that
escapes in it, `E t` the charged exposure, and `ι t` the escape bound: while the certificates hold, `y t` has a mean
of at most `ι t E t` given what has been observed. `W` is all that the units that escaped while they held bring about,
`E[W] ≤ ν E[∑ y t]`, and `W₀` all that comes by other routes. If the charges `(ν / x) ι t E t` sum to at most `L` on
every such path, a harm while the certificates hold, which needs `W₀ + W ≥ x`, has chance at most `E[W₀] / x + L`. -/
theorem size_ledger [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (hold : ℕ → Set Ω)
    (hhold : ∀ t, MeasurableSet[F t] (hold t)) (y E ι : ℕ → Ω → ℝ≥0∞) (hy : ∀ t, Measurable (y t))
    (hesc : ∀ t, ∀ᵐ ω ∂μ, ω ∈ hold t → (μ⁻[y t|F t]) ω ≤ ι t ω * E t ω) (W₀ W : Ω → ℝ≥0∞) (hW₀ : Measurable W₀)
    (hW : Measurable W) (ν x : ℝ≥0) (hx : 0 < x)
    (hmean : ∫⁻ ω, W ω ∂μ ≤ ν * ∫⁻ ω, ∑' t, (hold t).indicator (y t) ω ∂μ) (L : ℝ≥0∞)
    (hcharge : ∀ᵐ ω ∂μ, ∑' t, (hold t).indicator (fun ω => ν / x * (ι t ω * E t ω)) ω ≤ L) (harm : Set Ω)
    (hharm : ∀ᵐ ω ∂μ, ω ∈ harm → x ≤ W₀ ω + W ω) : μ harm ≤ (∫⁻ ω, W₀ ω ∂μ) / x + L := by
  sorry

/-- **What size can bound, (c): attained.** One unit that brings about `x` with chance `ν / x ≤ 1`, and nothing
otherwise, brings about `ν` on average and reaches `x` with chance exactly `ν / x`. -/
theorem size_attained (ν x : ℝ≥0) (hx : 0 < x) (hν : ν ≤ x) :
    ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧ ∫⁻ w, (w : ℝ≥0∞) ∂ρ = ν ∧ ρ {w | x ≤ w} = ν / x := by
  sorry

/-- **What size can bound, (d).** `s j i` is the size of the `i`-th piece of step `j` (`0` if there is none), and
`o j i` what it sets off, on average at most `R` times its size given all that is known at the step. A release of at
most `b` on average then adds at most `R ^ j b` in step `j`, and at most `b / (1 − R)` in all, if `R < 1`. -/
theorem set_off_total [IsProbabilityMeasure μ] (F : Filtration ℕ mΩ) (s o : ℕ → ℕ → Ω → ℝ≥0∞)
    (hs : ∀ j i, Measurable (s j i)) (ho : ∀ j i, Measurable (o j i)) (R b : ℝ≥0) (hR : R < 1)
    (hset : ∀ j i, ∀ᵐ ω ∂μ, (μ⁻[o j i|F j]) ω ≤ R * s j i ω)
    (hnext : ∀ j, ∀ᵐ ω ∂μ, ∑' i, s (j + 1) i ω ≤ ∑' i, o j i ω) (h0 : ∫⁻ ω, ∑' i, s 0 i ω ∂μ ≤ b) :
    (∀ j, ∫⁻ ω, ∑' i, s j i ω ∂μ ≤ R ^ j * b) ∧ ∫⁻ ω, ∑' j, ∑' i, s j i ω ∂μ ≤ (b / (1 - R) : ℝ≥0) := by
  sorry

end Size

section Branching

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-- (definition) How many pieces there are in generation `n`: one at first, and then all that the pieces of the
generation before set off. -/
def gen (ξ : ℕ → ℕ → Ω → ℕ) : ℕ → Ω → ℕ
  | 0 => fun _ => 1
  | n + 1 => fun ω => ∑ i ∈ range (gen ξ n ω), ξ n i ω

/-- (definition) The function `g` that generates the law `P`: `g(s) = ∑ P(k) s ^ k`. -/
noncomputable def pgf (P : Measure ℕ) (s : ℝ≥0∞) : ℝ≥0∞ := ∫⁻ k, s ^ k ∂P

/-- (definition) Each piece, on its own, sets off a number of pieces with the one law `P`: `ξ n i` is what the `i`-th
piece of generation `n` sets off. -/
structure Branching (μ : Measure Ω) (P : Measure ℕ) (ξ : ℕ → ℕ → Ω → ℕ) : Prop where
  meas : ∀ n i, Measurable (ξ n i)
  law : ∀ n i, μ.map (ξ n i) = P
  indep : iIndepFun (fun (q : ℕ × ℕ) (ω : Ω) => ξ q.1 q.2 ω) μ

/-- (helper) There is such a process for every law `P`. -/
theorem branching_exists (P : Measure ℕ) [IsProbabilityMeasure P] :
    ∃ (μ : Measure (ℕ × ℕ → ℕ)) (_ : IsProbabilityMeasure μ), Branching μ P fun n i ω => ω (n, i) := by
  sorry

/-- (helper) A sum of a random number of terms is measurable. -/
theorem sum_upto_meas {Ω : Type*} [MeasurableSpace Ω] (N : Ω → ℕ) (hN : Measurable N) (f : ℕ → Ω → ℕ)
    (hf : ∀ i, Measurable (f i)) : Measurable fun ω => ∑ i ∈ range (N ω), f i ω := by
  sorry

/-- (definition) What the pieces listed in `S` set off. -/
@[instance_reducible] def before (ξ : ℕ → ℕ → Ω → ℕ) (S : Set (ℕ × ℕ)) : MeasurableSpace Ω :=
  ⨆ q ∈ S, MeasurableSpace.comap (fun ω => ξ q.1 q.2 ω) inferInstance

omit mΩ in
/-- (helper) Generation `n` is decided by what the generations before it set off. -/
theorem gen_known (ξ : ℕ → ℕ → Ω → ℕ) (n : ℕ) : Measurable[before ξ {q | q.1 < n}] (gen ξ n) := by
  sorry

omit mΩ in
/-- (helper) What a generation sets off is known from it. -/
theorem power_known (ξ : ℕ → ℕ → Ω → ℕ) (n i : ℕ) (s : ℝ≥0∞) :
    Measurable[before ξ {q | q.1 = n}] fun ω => s ^ ξ n i ω := by
  sorry

/-- (helper) `k` pieces of one generation, by independence. -/
theorem power_mean {P : Measure ℕ} {ξ : ℕ → ℕ → Ω → ℕ} (h : Branching μ P ξ) (n k : ℕ) (s : ℝ≥0∞) :
    ∫⁻ ω, ∏ i ∈ range k, s ^ ξ n i ω ∂μ = pgf P s ^ k := by
  sorry

/-- (helper) A mean, by the values of a count. -/
theorem by_value (N : Ω → ℕ) (hN : Measurable N) (f : ℕ → Ω → ℝ≥0∞) (hf : ∀ k, Measurable (f k)) :
    ∫⁻ ω, f (N ω) ω ∂μ = ∑' k, ∫⁻ ω, (N ⁻¹' {k}).indicator (fun _ => 1) ω * f k ω ∂μ := by
  sorry

/-- (helper) What some pieces set off are events. -/
theorem before_le {P : Measure ℕ} {ξ : ℕ → ℕ → Ω → ℕ} (h : Branching μ P ξ) (S : Set (ℕ × ℕ)) : before ξ S ≤ mΩ := by
  sorry

/-- (helper) A generation is independent of those before it. -/
theorem rounds_apart {P : Measure ℕ} {ξ : ℕ → ℕ → Ω → ℕ} (h : Branching μ P ξ) (n : ℕ) :
    Indep (before ξ {q | q.1 < n}) (before ξ {q | q.1 = n}) μ := by
  sorry

/-- (helper) The next generation, given that this one has `k` pieces. -/
theorem one_value {P : Measure ℕ} {ξ : ℕ → ℕ → Ω → ℕ} (h : Branching μ P ξ) (n k : ℕ) (s : ℝ≥0∞) :
    ∫⁻ ω, (gen ξ n ⁻¹' {k}).indicator (fun _ => 1) ω * ∏ i ∈ range k, s ^ ξ n i ω ∂μ =
      (∫⁻ ω, (gen ξ n ⁻¹' {k}).indicator (fun _ => 1) ω ∂μ) * pgf P s ^ k := by
  sorry

/-- (helper) One generation more is one more use of `g`. -/
theorem next_gen {P : Measure ℕ} {ξ : ℕ → ℕ → Ω → ℕ} (h : Branching μ P ξ) (n : ℕ) (s : ℝ≥0∞) :
    ∫⁻ ω, s ^ gen ξ (n + 1) ω ∂μ = ∫⁻ ω, pgf P s ^ gen ξ n ω ∂μ := by
  sorry

/-- (helper) Generation `n` is generated by `g` used `n` times. -/
theorem gen_pgf [IsProbabilityMeasure μ] {P : Measure ℕ} {ξ : ℕ → ℕ → Ω → ℕ} (h : Branching μ P ξ) (n : ℕ) :
    ∀ s : ℝ≥0∞, ∫⁻ ω, s ^ gen ξ n ω ∂μ = (pgf P)^[n] s := by
  sorry

/-- (helper) `g` rises. -/
theorem pgf_mono (P : Measure ℕ) : Monotone (pgf P) := by
  sorry

/-- (helper) `g` used again and again from `0` rises to the least root of `g(s) = s` in `[0, 1]`. -/
theorem least_root (P : Measure ℕ) [IsProbabilityMeasure P] :
    IsLeast {s | s ≤ 1 ∧ pgf P s = s} (⨆ n, (pgf P)^[n] 0) := by
  sorry

/-- (helper) The line never dies out with chance one less that root. -/
theorem lives_on [IsProbabilityMeasure μ] {P : Measure ℕ} [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → ℕ}
    (h : Branching μ P ξ) :
    μ {ω | ∀ n, 0 < gen ξ n ω} = 1 - ⨆ n, (pgf P)^[n] 0 := by
  sorry

/-- (helper) At a mean above one, `g(s) ≤ s` at some `s < 1`. -/
theorem root_below_one (P : Measure ℕ) [IsProbabilityMeasure P] (hR : 1 < ∫⁻ k, (k : ℝ≥0∞) ∂P) :
    ∃ s : ℝ≥0∞, s < 1 ∧ pgf P s ≤ s := by
  sorry

/-- **What size can bound, (e).** Each piece, on its own, sets off a number of like pieces with one law `P`, of mean
above one (it may be infinite). Let `q` be the least root in `[0, 1]` of `q = g(q)`. Then `1 − q > 0`; the line never
dies out with chance `1 − q`; and from one piece of any size `z > 0` the total passes every threshold `x` with chance
at least `1 − q`. -/
theorem grows_past [IsProbabilityMeasure μ] {P : Measure ℕ} [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → ℕ}
    (h : Branching μ P ξ) (hR : 1 < ∫⁻ k, (k : ℝ≥0∞) ∂P) :
    ∃ q, IsLeast {s | s ≤ 1 ∧ pgf P s = s} q ∧ 0 < 1 - q ∧ μ {ω | ∀ n, 0 < gen ξ n ω} = 1 - q ∧
      ∀ (z : ℝ) (x : ℝ), 0 < z → 1 - q ≤ μ {ω | ∃ n, x < z * ∑ j ∈ range n, (gen ξ j ω : ℝ)} := by
  sorry

/-- **What size can bound, (e): the geometric law.** With `P(k) = (1 − a) a ^ k` and `a = R / (1 + R)` the mean is
`R`, and for `R > 1` the least root is `1 / R`. -/
theorem geometric_root (P : Measure ℕ) (R : ℝ≥0) (hR : 1 < R)
    (hP : ∀ k, P {k} = ((1 / (1 + R) * (R / (1 + R)) ^ k : ℝ≥0) : ℝ≥0∞)) :
    ∫⁻ k, (k : ℝ≥0∞) ∂P = R ∧ IsLeast {s | s ≤ 1 ∧ pgf P s = s} ((1 / R : ℝ≥0) : ℝ≥0∞) := by
  sorry

/-- **One piece passes every threshold (after "What size can bound", (e)).** With the geometric law of mean `R > 1`,
one piece of any size `z > 0` passes every `x` with chance at least `1 − 1 / R`. -/
theorem geometric_survives [IsProbabilityMeasure μ] {P : Measure ℕ} [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → ℕ}
    (h : Branching μ P ξ) (R : ℝ≥0) (hR : 1 < R)
    (hP : ∀ k, P {k} = ((1 / (1 + R) * (R / (1 + R)) ^ k : ℝ≥0) : ℝ≥0∞)) (z x : ℝ) (hz : 0 < z) :
    1 - ((1 / R : ℝ≥0) : ℝ≥0∞) ≤ μ {ω | ∃ n, x < z * ∑ j ∈ range n, (gen ξ j ω : ℝ)} := by
  sorry

/-- **Where the rate is known only on average.** With `R` equal to `0` or `3/2` with equal chance, the mean is below
one. With the geometric law (`geometric_survives`) one piece still passes every threshold with chance at least
`(1/2)(1 − 2/3) = 1/6`. (For another law of mean `3/2` the chance can be smaller: `WearOutControls.another_law_less`.)
-/
theorem worked_two_rates : (1 / 2 : ℝ) * 0 + 1 / 2 * (3 / 2) < 1 ∧ (1 / 2 : ℝ) * (1 - 1 / (3 / 2)) = 1 / 6 := by
  sorry

end Branching

end Veil.WearOut
