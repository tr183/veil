/-
veil: three lines of defense (creation, thresholds, removal): Propositions 10.12 to 10.16. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/ThreeLines.lean` repeats every definition and statement word for word.
It states the analytic cores of Propositions 10.12 to 10.16 and of the costs paragraph. The probabilistic steps are not
stated, as in `Horizon_Statements.lean`: the step from histories to the survival recursion, the per-unit bound at entry,
and Poisson thinning and superposition. The proof of each proposition names them.
The blind read changed two statements: `pow_floor_not_summable` now also states the floor on the Poisson tail that the
paper claims and its docstring names, and `successors_decaying` takes the paper's two-index shares
`δ_S / (ℓ (ℓ + 1) i (i + 1))`.
-/
import Mathlib

open scoped BigOperators
open Filter Topology MeasureTheory Finset

namespace Veil.ThreeLines

/-! ### Proposition 10.12: units times the chance of each -/

/-- **Proposition 10.12 (units times the chance of each).** Let `E j` be the event that the `j`-th harmful unit
enters, and `H j ⊆ E j` the event that it harms, with `μ (H j) ≤ ρ * μ (E j)`: each unit harms with chance at most
`ρ` given the history at its entry. Then the chance that some unit harms is at most `ρ` times the sum of the entry
chances, which is the expected number of units. The step from the per-unit bound given the history at entry to
`μ (H j) ≤ ρ * μ (E j)` is the proof's first line and is not stated here. -/
theorem units_times_chance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (E H : ℕ → Set Ω) (ρ : ENNReal)
    (hHE : ∀ j, μ (H j) ≤ ρ * μ (E j)) :
    μ (⋃ j, H j) ≤ ρ * ∑' j, μ (E j) := by
  sorry

/-! ### Proposition 10.13: a unit that persists -/

/-- **Proposition 10.13(a), the leak floor.** For any exposure `e ∈ [0, D]`, the larger of the served route's chance
`γ s e` and the refused route's `γ λ (D − e)` is at least `γ min(s, λ) D / 2`. -/
theorem leak_floor (γ s lam D e : ℝ) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hl : 0 ≤ lam) (he0 : 0 ≤ e) (heD : e ≤ D) :
    γ * min s lam * D / 2 ≤ max (γ * s * e) (γ * lam * (D - e)) := by
  sorry

/-- **Proposition 10.13(a), additive form.** Where the two routes' chances add, as in (H), the floor is
`γ min(s, λ) D`. -/
theorem leak_floor_additive (γ s lam D e : ℝ) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hl : 0 ≤ lam) (he0 : 0 ≤ e)
    (heD : e ≤ D) :
    γ * min s lam * D ≤ γ * s * e + γ * lam * (D - e) := by
  sorry

/-- **Proposition 10.13(c), negative control.** A constant leak `λ > 0` after removal is not summable. So the
per-round comparison `λ ≤ ι` of Proposition 10.7 yields no lifetime bound. -/
theorem const_leak_not_summable (lam : ℝ) (hl : 0 < lam) : ¬ Summable (fun _ : ℕ => lam) := by
  sorry

/-! ### Proposition 10.14: the first attempt -/

/-- **Proposition 10.14, a floor that varies.** If the chance `S t` of no harm in the first `t` rounds starts at
most `1`, and each round keeps at most the share `1 − q t` of it, with `0 ≤ q t ≤ 1`, then
`S T ≤ ∏_{t<T} (1 − q t)`. This generalizes `Veil.survival_floor` to a floor that varies by round. -/
theorem survival_varying_floor (S q : ℕ → ℝ) (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t ≤ 1) (hS0 : S 0 ≤ 1)
    (hstep : ∀ t, S (t + 1) ≤ (1 - q t) * S t) (T : ℕ) :
    S T ≤ ∏ t ∈ range T, (1 - q t) := by
  sorry

/-- **Proposition 10.14, products along histories.** If the round chances `h t` along a history are at least the
floors `q t`, with `0 ≤ q t ≤ h t ≤ 1`, the history's survival product is at most the floors'. -/
theorem prod_one_sub_le_of_floor (q h : ℕ → ℝ) (hq0 : ∀ t, 0 ≤ q t) (hqh : ∀ t, q t ≤ h t)
    (hh1 : ∀ t, h t ≤ 1) (T : ℕ) :
    ∏ t ∈ range T, (1 - h t) ≤ ∏ t ∈ range T, (1 - q t) := by
  sorry

/-- **Proposition 10.14, the first attempt makes harm certain.** If the first-attempt floors
`β t * γ t * s t * ℓ t` lie in `[0, 1]` and their sum diverges, the chance `S t` of no harm tends to zero. Removal
does not appear. -/
theorem first_attempt_certain (β γ s ℓ S : ℕ → ℝ) (h0 : ∀ t, 0 ≤ β t * γ t * s t * ℓ t)
    (h1 : ∀ t, β t * γ t * s t * ℓ t ≤ 1) (hdiv : ¬ Summable (fun t => β t * γ t * s t * ℓ t))
    (hS0 : S 0 ≤ 1) (hS : ∀ t, 0 ≤ S t) (hstep : ∀ t, S (t + 1) ≤ (1 - β t * γ t * s t * ℓ t) * S t) :
    Tendsto S atTop (𝓝 0) := by
  sorry

/-! ### Proposition 10.15: thresholds -/

/-- **Proposition 10.15, units needed.** With seat cap `c > 0` per unit and a room of `R` seats counted with the
adversary, `m` units holding `c` seats each reach the harmful level `z` exactly when `m ≥ ⌈(z − R)/c⌉`, written in ℕ as
`(z − R + c − 1) / c`. -/
theorem units_needed_iff (z R c m : ℕ) (hc : 0 < c) : z ≤ m * c + R ↔ (z - R + c - 1) / c ≤ m := by
  sorry

/-- **Proposition 10.15, the example of Proposition 13.6.** With harmful level `34`, cap `5` and room `2`, seven units
at the cap reach the harmful level and six do not: the margin is one unit; units that hold fewer need not. -/
theorem quorum_margin_example : 34 ≤ 7 * 5 + 2 ∧ 6 * 5 + 2 < 34 := by
  sorry

/-- **Proposition 10.15(a), a patient coalition (Markov).** For any nonnegative integrable count `X` of harmful
entries over all time and any `k > 0`, the chance that `X ≥ k` is at most `E[X]/k`, whatever the dependence. -/
theorem patient_capture_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : 0 ≤ᵐ[μ] X) (hint : Integrable X μ) (k : ℝ) (hk : 0 < k) :
    μ.real {ω | k ≤ X ω} ≤ (∫ ω, X ω ∂μ) / k := by
  sorry

/-- **Proposition 10.15(a), entries after every round.** If at least one unit enters in round `t` with chance at
least `β t ∈ [0, 1]`, and `∑ β t` diverges, then the chance of no entry in rounds `t₀, …, T − 1` tends to zero for
every `t₀`. So an entry after every round is certain, and by induction so are `m*` entries. -/
theorem entries_after_every_round (β : ℕ → ℝ) (h0 : ∀ t, 0 ≤ β t) (h1 : ∀ t, β t ≤ 1)
    (hdiv : ¬ Summable β) (t₀ : ℕ) :
    Tendsto (fun T => ∏ t ∈ Ico t₀ T, (1 - β t)) atTop (𝓝 0) := by
  sorry

/-- **Proposition 10.15(b), the Poisson tail.** Partial sums of `P(Poisson(μ) ≥ j)` are at most `μ^j / j!`. -/
theorem poisson_tail_partial_le (μ : ℝ) (hμ : 0 ≤ μ) (j n : ℕ) :
    ∑ i ∈ range n, Real.exp (-μ) * μ ^ (j + i) / (Nat.factorial (j + i)) ≤ μ ^ j / (Nat.factorial j) := by
  sorry

/-- **Proposition 10.15(b), the shift.** For `B` Poisson`(b)` and `g ≥ 0`, `E[1{B ≥ 1} g(B)] ≤ b E[g(B + 1)]`,
stated term by term on partial sums. -/
theorem poisson_shift_partial (b : ℝ) (hb : 0 ≤ b) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (n : ℕ) :
    ∑ k ∈ range n, Real.exp (-b) * b ^ (k + 1) / (Nat.factorial (k + 1)) * g (k + 1)
      ≤ b * ∑ k ∈ range n, Real.exp (-b) * b ^ k / (Nat.factorial k) * g (k + 1) := by
  sorry

/-- The mean number of units present before round `t`: `μ 0 = 0`, `μ (t + 1) = (1 − τ) μ t + b t`. -/
def meanPresent (τ : ℝ) (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - τ) * meanPresent τ b t + b t

/-- **Proposition 10.15(b), the closed form (Hölder and Young).** For `0 < τ ≤ 1`, `b ≥ 0` and `m ≥ 1`,
`∑_{t<T} b t * μ(t+1)^(m−1) ≤ (∑_{t<T} b t ^ m) / τ^(m−1)`. Dividing by `(m − 1)!` gives the bound on the chance of
a capture. -/
theorem threshold_closed_form (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (b : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t)
    (m T : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ range T, b t * meanPresent τ b (t + 1) ^ (m - 1) ≤ (∑ t ∈ range T, b t ^ m) / τ ^ (m - 1) := by
  sorry

/-- **Proposition 10.15(b), the lower bound diverges with `∑ b^m`.** For bounded `b t ∈ [0, b̄]`, `exp(−b̄) b t ^ m / m!`
is a floor on `P(Poisson(b t) ≥ m)`: it is at most every partial sum of that tail with at least one term. These
per-round floors are not summable when `∑ b t ^ m` is not. With `entries_after_every_round`, a capture after every
round is then certain. -/
theorem pow_floor_not_summable (b : ℕ → ℝ) (bbar : ℝ) (hb0 : ∀ t, 0 ≤ b t) (hbb : ∀ t, b t ≤ bbar) (m : ℕ)
    (hdiv : ¬ Summable (fun t => b t ^ m)) :
    (∀ t n, Real.exp (-bbar) * b t ^ m / (Nat.factorial m) ≤
      ∑ i ∈ range (n + 1), Real.exp (-b t) * b t ^ (m + i) / (Nat.factorial (m + i))) ∧
    ¬ Summable (fun t => Real.exp (-bbar) * b t ^ m / (Nat.factorial m)) := by
  sorry

/-- **Proposition 10.15(b), the stationary mean.** With constant entries `b` and ending rate `τ ≠ 0`, the mean `b/τ`
is a fixed point of the recursion of `meanPresent`. -/
theorem stationary_mean (b τ : ℝ) (hτ : τ ≠ 0) : (1 - τ) * (b / τ) + b = b / τ := by
  sorry

/-- **Proposition 10.15(d), weeding units that wait costs the honest.** If a rule flags a waiting adversarial unit
with chance `ν ≥ κ_d`, and approximate mimicry (`Veil.mimicry_tv`) gives `ν ≤ α + d_TV` with `α` the chance of
flagging an honest unit, then `α ≥ κ_d − d_TV`. -/
theorem weeding_costs_honest (α κd dTV ν : ℝ) (hmim : ν ≤ α + dTV) (hk : κd ≤ ν) : κd - dTV ≤ α := by
  sorry

/-! ### Proposition 10.16: lines that fail together -/

/-- **Proposition 10.16(a), Fréchet.** Whatever the dependence, all three lines fail together with chance at most
the least of their chances. -/
theorem inter_three_le_min {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A B C : Set Ω) :
    μ (A ∩ B ∩ C) ≤ min (μ A) (min (μ B) (μ C)) := by
  sorry

/-- **Proposition 10.16(b), the beta-factor form.** With a common cause of chance `s_c` and independent failure
chances `p i` outside it, the joint chance `s_c + (1 − s_c) p₁ p₂ p₃` is at least `s_c` and at most each line's own
chance `s_c + (1 − s_c) p i`. -/
theorem beta_factor_bounds (sc p₁ p₂ p₃ : ℝ) (hsc0 : 0 ≤ sc) (hsc1 : sc ≤ 1)
    (h₁0 : 0 ≤ p₁) (h₁1 : p₁ ≤ 1) (h₂0 : 0 ≤ p₂) (h₂1 : p₂ ≤ 1) (h₃0 : 0 ≤ p₃) (h₃1 : p₃ ≤ 1) :
    sc ≤ sc + (1 - sc) * (p₁ * p₂ * p₃) ∧
      sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₁ ∧
      sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₂ ∧
      sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₃ := by
  sorry

/-! ### Section 10, what the lines cost the honest -/

/-- **Costs to the honest, decaying shares.** If the `i`-th successor (`i ≥ 1`) of the `ℓ`-th lineage (`ℓ ≥ 1`), in
the order of their origin records, is given the share `δ_S / (ℓ (ℓ + 1) i (i + 1)) ≥ ε₀ > 0` (Section 10,
*Successors*), then `(ℓ i)² < δ_S / ε₀`: the `ℓ`-th lineage has fewer than `√(δ_S/ε₀)/ℓ` successors certified, and no
lineage from `√(δ_S/ε₀)` on has any. -/
theorem successors_decaying (δ ε : ℝ) (hε : 0 < ε) (ℓ i : ℕ) (hℓ : 1 ≤ ℓ) (hi : 1 ≤ i)
    (h : ε ≤ δ / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * ((i : ℝ) * ((i : ℝ) + 1)))) : ((ℓ : ℝ) * (i : ℝ)) ^ 2 < δ / ε := by
  sorry

/-- **Costs to the honest, even charges.** If `n` new units are each charged at least `ε₀ > 0` from `δ_S`, then
`n ≤ δ_S / ε₀`. -/
theorem successors_even (δ ε : ℝ) (hε : 0 < ε) (n : ℕ) (h : (n : ℝ) * ε ≤ δ) : (n : ℝ) ≤ δ / ε := by
  sorry

end Veil.ThreeLines
