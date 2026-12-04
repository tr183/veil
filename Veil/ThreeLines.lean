/-
veil: three lines of defense (creation, thresholds, removal): Propositions 10.12 to 10.16. PROOFS, 4 December 2026.
The definitions and statements are those of statements/ThreeLines_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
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
  calc μ (⋃ j, H j) ≤ ∑' j, μ (H j) := measure_iUnion_le H
    _ ≤ ∑' j, ρ * μ (E j) := tsum_le_tsum hHE
    _ = ρ * ∑' j, μ (E j) := ENNReal.tsum_mul_left

/-! ### Proposition 10.13: a unit that persists -/

/-- **Proposition 10.13(a), the leak floor.** For any exposure `e ∈ [0, D]`, the larger of the served route's chance
`γ s e` and the refused route's `γ λ (D − e)` is at least `γ min(s, λ) D / 2`. -/
theorem leak_floor (γ s lam D e : ℝ) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hl : 0 ≤ lam) (he0 : 0 ≤ e) (heD : e ≤ D) :
    γ * min s lam * D / 2 ≤ max (γ * s * e) (γ * lam * (D - e)) := by
  have h1 : min s lam * e ≤ s * e := mul_le_mul_of_nonneg_right (min_le_left _ _) he0
  have h2 : min s lam * (D - e) ≤ lam * (D - e) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
  have h3 : min s lam * D ≤ s * e + lam * (D - e) := by
    have e3 : min s lam * D = min s lam * e + min s lam * (D - e) := by ring
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hγ
  have h5 := le_max_left (γ * s * e) (γ * lam * (D - e))
  have h6 := le_max_right (γ * s * e) (γ * lam * (D - e))
  nlinarith

/-- **Proposition 10.13(a), additive form.** Where the two routes' chances add, as in (H), the floor is
`γ min(s, λ) D`. -/
theorem leak_floor_additive (γ s lam D e : ℝ) (hγ : 0 ≤ γ) (hs : 0 ≤ s) (hl : 0 ≤ lam) (he0 : 0 ≤ e)
    (heD : e ≤ D) :
    γ * min s lam * D ≤ γ * s * e + γ * lam * (D - e) := by
  have h1 : min s lam * e ≤ s * e := mul_le_mul_of_nonneg_right (min_le_left _ _) he0
  have h2 : min s lam * (D - e) ≤ lam * (D - e) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
  have h3 : min s lam * D ≤ s * e + lam * (D - e) := by
    have e3 : min s lam * D = min s lam * e + min s lam * (D - e) := by ring
    linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hγ
  nlinarith

/-- **Proposition 10.13(c), negative control.** A constant leak `λ > 0` after removal is not summable. So the
per-round comparison `λ ≤ ι` of Proposition 10.7 yields no lifetime bound. -/
theorem const_leak_not_summable (lam : ℝ) (hl : 0 < lam) : ¬ Summable (fun _ : ℕ => lam) := by
  intro h
  rw [summable_const_iff] at h
  exact hl.ne' h

/-! ### Proposition 10.14: the first attempt -/

/-- **Proposition 10.14, a floor that varies.** If the chance `S t` of no harm in the first `t` rounds starts at
most `1`, and each round keeps at most the share `1 − q t` of it, with `0 ≤ q t ≤ 1`, then
`S T ≤ ∏_{t<T} (1 − q t)`. This generalizes `Veil.survival_floor` to a floor that varies by round. -/
theorem survival_varying_floor (S q : ℕ → ℝ) (hq0 : ∀ t, 0 ≤ q t) (hq1 : ∀ t, q t ≤ 1) (hS0 : S 0 ≤ 1)
    (hstep : ∀ t, S (t + 1) ≤ (1 - q t) * S t) (T : ℕ) :
    S T ≤ ∏ t ∈ range T, (1 - q t) := by
  induction T with
  | zero => simpa using hS0
  | succ n ih =>
    rw [Finset.prod_range_succ]
    calc S (n + 1) ≤ (1 - q n) * S n := hstep n
      _ ≤ (1 - q n) * ∏ t ∈ range n, (1 - q t) := mul_le_mul_of_nonneg_left ih (by linarith [hq1 n])
      _ = (∏ t ∈ range n, (1 - q t)) * (1 - q n) := mul_comm _ _

/-- **Proposition 10.14, products along histories.** If the round chances `h t` along a history are at least the
floors `q t`, with `0 ≤ q t ≤ h t ≤ 1`, the history's survival product is at most the floors'. -/
theorem prod_one_sub_le_of_floor (q h : ℕ → ℝ) (hq0 : ∀ t, 0 ≤ q t) (hqh : ∀ t, q t ≤ h t)
    (hh1 : ∀ t, h t ≤ 1) (T : ℕ) :
    ∏ t ∈ range T, (1 - h t) ≤ ∏ t ∈ range T, (1 - q t) := by
  apply Finset.prod_le_prod₀
  · intro t _
    linarith [hh1 t]
  · intro t _
    linarith [hqh t]

/-- **Proposition 10.14, the first attempt makes harm certain.** If the first-attempt floors
`β t * γ t * s t * ℓ t` lie in `[0, 1]` and their sum diverges, the chance `S t` of no harm tends to zero. Removal
does not appear. -/
theorem first_attempt_certain (β γ s ℓ S : ℕ → ℝ) (h0 : ∀ t, 0 ≤ β t * γ t * s t * ℓ t)
    (h1 : ∀ t, β t * γ t * s t * ℓ t ≤ 1) (hdiv : ¬ Summable (fun t => β t * γ t * s t * ℓ t))
    (hS0 : S 0 ≤ 1) (hS : ∀ t, 0 ≤ S t) (hstep : ∀ t, S (t + 1) ≤ (1 - β t * γ t * s t * ℓ t) * S t) :
    Tendsto S atTop (𝓝 0) := by
  have hS' : ∀ T, S T ≤ ∏ t ∈ range T, (1 - β t * γ t * s t * ℓ t) :=
    survival_varying_floor S (fun t => β t * γ t * s t * ℓ t) h0 h1 hS0 hstep
  have hP : ∀ T, ∏ t ∈ range T, (1 - β t * γ t * s t * ℓ t) ≤
      Real.exp (-∑ t ∈ range T, β t * γ t * s t * ℓ t) := by
    intro T
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro t _
      linarith [h1 t]
    · intro t _
      linarith [Real.add_one_le_exp (-(β t * γ t * s t * ℓ t))]
  have hsum : Tendsto (fun T => ∑ t ∈ range T, β t * γ t * s t * ℓ t) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg h0).mp hdiv
  have hexp : Tendsto (fun T => Real.exp (-∑ t ∈ range T, β t * γ t * s t * ℓ t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp hS (fun T => (hS' T).trans (hP T))

/-! ### Proposition 10.15: thresholds -/

/-- **Proposition 10.15, units needed.** With seat cap `c > 0` per unit and a room of `R` seats counted with the
adversary, `m` units holding `c` seats each reach the harmful level `z` exactly when `m ≥ ⌈(z − R)/c⌉`, written in ℕ as
`(z − R + c − 1) / c`. -/
theorem units_needed_iff (z R c m : ℕ) (hc : 0 < c) : z ≤ m * c + R ↔ (z - R + c - 1) / c ≤ m := by
  rw [Nat.div_le_iff_le_mul_add_pred hc, mul_comm c m]
  generalize m * c = k
  omega

/-- **Proposition 10.15, the example of Proposition 13.6.** With harmful level `34`, cap `5` and room `2`, seven units
at the cap reach the harmful level and six do not: the margin is one unit; units that hold fewer need not. -/
theorem quorum_margin_example : 34 ≤ 7 * 5 + 2 ∧ 6 * 5 + 2 < 34 := by
  constructor <;> norm_num

/-- **Proposition 10.15(a), a patient coalition (Markov).** For any nonnegative integrable count `X` of harmful
entries over all time and any `k > 0`, the chance that `X ≥ k` is at most `E[X]/k`, whatever the dependence. -/
theorem patient_capture_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : 0 ≤ᵐ[μ] X) (hint : Integrable X μ) (k : ℝ) (hk : 0 < k) :
    μ.real {ω | k ≤ X ω} ≤ (∫ ω, X ω ∂μ) / k := by
  have h := mul_meas_ge_le_integral_of_nonneg hX hint k
  rw [le_div_iff₀ hk, mul_comm]
  exact h

/-- **Proposition 10.15(a), entries after every round.** If at least one unit enters in round `t` with chance at
least `β t ∈ [0, 1]`, and `∑ β t` diverges, then the chance of no entry in rounds `t₀, …, T − 1` tends to zero for
every `t₀`. So an entry after every round is certain, and by induction so are `m*` entries. -/
theorem entries_after_every_round (β : ℕ → ℝ) (h0 : ∀ t, 0 ≤ β t) (h1 : ∀ t, β t ≤ 1)
    (hdiv : ¬ Summable β) (t₀ : ℕ) :
    Tendsto (fun T => ∏ t ∈ Ico t₀ T, (1 - β t)) atTop (𝓝 0) := by
  have hS : Tendsto (fun T => ∑ t ∈ range T, β t) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg h0).mp hdiv
  have hI : Tendsto (fun T => ∑ t ∈ Ico t₀ T, β t) atTop atTop := by
    have h2 : Tendsto (fun T => ∑ t ∈ range T, β t + -∑ t ∈ range t₀, β t) atTop atTop :=
      tendsto_atTop_add_const_right _ _ hS
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with T hT
    rw [Finset.sum_Ico_eq_sub _ hT, sub_eq_add_neg]
  have hexp : Tendsto (fun T => Real.exp (-∑ t ∈ Ico t₀ T, β t)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hI
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hexp (fun T => ?_) (fun T => ?_)
  · exact Finset.prod_nonneg fun t _ => by linarith [h1 t]
  · show ∏ t ∈ Ico t₀ T, (1 - β t) ≤ Real.exp (-∑ t ∈ Ico t₀ T, β t)
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun t _ => by linarith [h1 t])
      (fun t _ => by linarith [Real.add_one_le_exp (-β t)])

/-- **Proposition 10.15(b), the Poisson tail.** Partial sums of `P(Poisson(μ) ≥ j)` are at most `μ^j / j!`. -/
theorem poisson_tail_partial_le (μ : ℝ) (hμ : 0 ≤ μ) (j n : ℕ) :
    ∑ i ∈ range n, Real.exp (-μ) * μ ^ (j + i) / (Nat.factorial (j + i)) ≤ μ ^ j / (Nat.factorial j) := by
  have hj : (0 : ℝ) < Nat.factorial j := by exact_mod_cast Nat.factorial_pos j
  have hterm : ∀ i ∈ range n, Real.exp (-μ) * μ ^ (j + i) / (Nat.factorial (j + i)) ≤
      Real.exp (-μ) * (μ ^ j / (Nat.factorial j)) * (μ ^ i / (Nat.factorial i)) := by
    intro i _
    have hi : (0 : ℝ) < Nat.factorial i := by exact_mod_cast Nat.factorial_pos i
    have hfac : (Nat.factorial j : ℝ) * (Nat.factorial i : ℝ) ≤ (Nat.factorial (j + i) : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j i)
    have hnum : 0 ≤ Real.exp (-μ) * (μ ^ j * μ ^ i) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (pow_nonneg hμ _) (pow_nonneg hμ _))
    have e1 : Real.exp (-μ) * (μ ^ j / (Nat.factorial j)) * (μ ^ i / (Nat.factorial i)) =
        Real.exp (-μ) * (μ ^ j * μ ^ i) / ((Nat.factorial j : ℝ) * (Nat.factorial i : ℝ)) := by
      field_simp
    rw [e1, pow_add]
    exact div_le_div_of_nonneg_left hnum (mul_pos hj hi) hfac
  calc ∑ i ∈ range n, Real.exp (-μ) * μ ^ (j + i) / (Nat.factorial (j + i))
      ≤ ∑ i ∈ range n, Real.exp (-μ) * (μ ^ j / (Nat.factorial j)) * (μ ^ i / (Nat.factorial i)) :=
        Finset.sum_le_sum hterm
    _ = Real.exp (-μ) * (μ ^ j / (Nat.factorial j)) * ∑ i ∈ range n, μ ^ i / (Nat.factorial i) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-μ) * (μ ^ j / (Nat.factorial j)) * Real.exp μ := by
        apply mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hμ n)
        exact mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg hμ _) hj.le)
    _ = μ ^ j / (Nat.factorial j) := by
        rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **Proposition 10.15(b), the shift.** For `B` Poisson`(b)` and `g ≥ 0`, `E[1{B ≥ 1} g(B)] ≤ b E[g(B + 1)]`,
stated term by term on partial sums. -/
theorem poisson_shift_partial (b : ℝ) (hb : 0 ≤ b) (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (n : ℕ) :
    ∑ k ∈ range n, Real.exp (-b) * b ^ (k + 1) / (Nat.factorial (k + 1)) * g (k + 1)
      ≤ b * ∑ k ∈ range n, Real.exp (-b) * b ^ k / (Nat.factorial k) * g (k + 1) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hk : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  have hk1 : (Nat.factorial k : ℝ) ≤ Nat.factorial (k + 1) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have hA : 0 ≤ Real.exp (-b) * b ^ (k + 1) * g (k + 1) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hb _)) (hg _)
  calc Real.exp (-b) * b ^ (k + 1) / (Nat.factorial (k + 1)) * g (k + 1)
      = Real.exp (-b) * b ^ (k + 1) * g (k + 1) / (Nat.factorial (k + 1)) := by ring
    _ ≤ Real.exp (-b) * b ^ (k + 1) * g (k + 1) / (Nat.factorial k) := div_le_div_of_nonneg_left hA hk hk1
    _ = b * (Real.exp (-b) * b ^ k / (Nat.factorial k) * g (k + 1)) := by ring

/-- The mean number of units present before round `t`: `μ 0 = 0`, `μ (t + 1) = (1 − τ) μ t + b t`. -/
def meanPresent (τ : ℝ) (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - τ) * meanPresent τ b t + b t

/-- (helper) The mean number present is nonnegative when `τ ≤ 1` and entries are nonnegative. -/
theorem meanPresent_nonneg (τ : ℝ) (hτ1 : τ ≤ 1) (b : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t) :
    ∀ t, 0 ≤ meanPresent τ b t := by
  intro t
  induction t with
  | zero => exact le_refl _
  | succ n ih =>
    show 0 ≤ (1 - τ) * meanPresent τ b n + b n
    exact add_nonneg (mul_nonneg (by linarith) ih) (hb n)

/-- (helper) The tangent-line bound for `x ^ (k + 1)` at `y ≥ 0`: `(k + 1) x y^k ≤ x^(k+1) + k y^(k+1)`. -/
theorem blind_tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ k : ℕ, ((k : ℝ) + 1) * x * y ^ k ≤ x ^ (k + 1) + (k : ℝ) * y ^ (k + 1) := by
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
    have hmono : 0 ≤ (x ^ (n + 1) - y ^ (n + 1)) * (x - y) := by
      rcases le_total x y with h | h
      · have h' : x ^ (n + 1) ≤ y ^ (n + 1) := pow_le_pow_left₀ hx h _
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have h' : y ^ (n + 1) ≤ x ^ (n + 1) := pow_le_pow_left₀ hy h _
        exact mul_nonneg (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_right ih hy
    push_cast
    linear_combination h2 + hmono

/-- (helper) The Young step, by Jensen for `x ^ (k + 1)`: `τ^(k+1) Σ_{t<T} μ(t+1)^(k+1) ≤ Σ_{t<T} b t ^ (k+1)`. -/
theorem young (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (b : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t) (k T : ℕ) :
    τ ^ (k + 1) * ∑ t ∈ range T, meanPresent τ b (t + 1) ^ (k + 1) ≤ ∑ t ∈ range T, b t ^ (k + 1) := by
  have hmp := meanPresent_nonneg τ hτ1 b hb
  have hτne : τ ≠ 0 := hτ0.ne'
  have hτk : 0 ≤ τ ^ k := pow_nonneg hτ0.le k
  have h1τ : 0 ≤ 1 - τ := by linarith
  have hJ : ∀ t, τ ^ k * meanPresent τ b (t + 1) ^ (k + 1) ≤
      (1 - τ) * (τ ^ k * meanPresent τ b t ^ (k + 1)) + b t ^ (k + 1) := by
    intro t
    have h := (convexOn_pow (𝕜 := ℝ) (k + 1)).2 (Set.mem_Ici.mpr (hmp t))
      (Set.mem_Ici.mpr (div_nonneg (hb t) hτ0.le)) h1τ hτ0.le (by ring : (1 - τ) + τ = 1)
    simp only [smul_eq_mul] at h
    have heq : (1 - τ) * meanPresent τ b t + τ * (b t / τ) = meanPresent τ b (t + 1) := by
      show _ = (1 - τ) * meanPresent τ b t + b t
      rw [mul_div_cancel₀ (b t) hτne]
    rw [heq] at h
    have hpow : τ ^ k * (τ * (b t / τ) ^ (k + 1)) = b t ^ (k + 1) := by
      rw [div_pow]
      field_simp
      ring
    calc τ ^ k * meanPresent τ b (t + 1) ^ (k + 1)
        ≤ τ ^ k * ((1 - τ) * meanPresent τ b t ^ (k + 1) + τ * (b t / τ) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left h hτk
      _ = (1 - τ) * (τ ^ k * meanPresent τ b t ^ (k + 1)) + τ ^ k * (τ * (b t / τ) ^ (k + 1)) := by ring
      _ = (1 - τ) * (τ ^ k * meanPresent τ b t ^ (k + 1)) + b t ^ (k + 1) := by rw [hpow]
  have hsum := Finset.sum_le_sum (fun t (_ : t ∈ range T) => hJ t)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hA' : ∑ t ∈ range T, meanPresent τ b t ^ (k + 1) ≤
      ∑ t ∈ range T, meanPresent τ b (t + 1) ^ (k + 1) := by
    have h1 : ∑ t ∈ range T, meanPresent τ b t ^ (k + 1) ≤
        ∑ t ∈ range (T + 1), meanPresent τ b t ^ (k + 1) := by
      rw [Finset.sum_range_succ]
      have := pow_nonneg (hmp T) (k + 1)
      linarith
    rw [Finset.sum_range_succ'] at h1
    have h0 : meanPresent τ b 0 = 0 := rfl
    rw [h0, zero_pow (Nat.add_one_ne_zero k), add_zero] at h1
    exact h1
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA' hτk) h1τ
  rw [pow_succ]
  nlinarith

/-- **Proposition 10.15(b), the closed form (Hölder and Young).** For `0 < τ ≤ 1`, `b ≥ 0` and `m ≥ 1`,
`∑_{t<T} b t * μ(t+1)^(m−1) ≤ (∑_{t<T} b t ^ m) / τ^(m−1)`. Dividing by `(m − 1)!` gives the bound on the chance of
a capture. -/
theorem threshold_closed_form (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (b : ℕ → ℝ) (hb : ∀ t, 0 ≤ b t)
    (m T : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ range T, b t * meanPresent τ b (t + 1) ^ (m - 1) ≤ (∑ t ∈ range T, b t ^ m) / τ ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hA := young τ hτ0 hτ1 b hb k T
  have hmp := meanPresent_nonneg τ hτ1 b hb
  have hpos : 0 < τ ^ k := pow_pos hτ0 k
  rw [le_div_iff₀ hpos]
  have hstep : ∀ t ∈ range T, ((k : ℝ) + 1) * (b t * meanPresent τ b (t + 1) ^ k * τ ^ k) ≤
      b t ^ (k + 1) + (k : ℝ) * (τ ^ (k + 1) * meanPresent τ b (t + 1) ^ (k + 1)) := by
    intro t _
    have h := blind_tangent (b t) (τ * meanPresent τ b (t + 1)) (hb t)
      (mul_nonneg hτ0.le (hmp (t + 1))) k
    rw [mul_pow, mul_pow] at h
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkA := mul_le_mul_of_nonneg_left hA hk0
  have h3 : ((k : ℝ) + 1) * ((∑ t ∈ range T, b t * meanPresent τ b (t + 1) ^ k) * τ ^ k) ≤
      ((k : ℝ) + 1) * ∑ t ∈ range T, b t ^ (k + 1) := by
    linarith
  exact le_of_mul_le_mul_left h3 (by linarith)

/-- **Proposition 10.15(b), the lower bound diverges with `∑ b^m`.** For bounded `b t ∈ [0, b̄]`, `exp(−b̄) b t ^ m / m!`
is a floor on `P(Poisson(b t) ≥ m)`: it is at most every partial sum of that tail with at least one term. These
per-round floors are not summable when `∑ b t ^ m` is not. With `entries_after_every_round`, a capture after every
round is then certain. -/
theorem pow_floor_not_summable (b : ℕ → ℝ) (bbar : ℝ) (hb0 : ∀ t, 0 ≤ b t) (hbb : ∀ t, b t ≤ bbar) (m : ℕ)
    (hdiv : ¬ Summable (fun t => b t ^ m)) :
    (∀ t n, Real.exp (-bbar) * b t ^ m / (Nat.factorial m) ≤
      ∑ i ∈ range (n + 1), Real.exp (-b t) * b t ^ (m + i) / (Nat.factorial (m + i))) ∧
    ¬ Summable (fun t => Real.exp (-bbar) * b t ^ m / (Nat.factorial m)) := by
  refine ⟨fun t n => ?_, ?_⟩
  · rw [Finset.sum_range_succ']
    have hrest : 0 ≤ ∑ i ∈ range n, Real.exp (-b t) * b t ^ (m + (i + 1)) / (Nat.factorial (m + (i + 1))) :=
      Finset.sum_nonneg fun i _ =>
        div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (hb0 t) _)) (Nat.cast_nonneg _)
    have hexp : Real.exp (-bbar) ≤ Real.exp (-b t) := Real.exp_le_exp.mpr (by linarith [hbb t])
    have hpm : 0 ≤ b t ^ m / (Nat.factorial m : ℝ) := div_nonneg (pow_nonneg (hb0 t) _) (Nat.cast_nonneg _)
    have h1 : Real.exp (-bbar) * b t ^ m / (Nat.factorial m) ≤ Real.exp (-b t) * b t ^ m / (Nat.factorial m) := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hexp hpm
    simp only [Nat.add_zero]
    linarith
  · intro hs
    apply hdiv
    have hc : Real.exp (-bbar) / (Nat.factorial m : ℝ) ≠ 0 :=
      div_ne_zero (Real.exp_pos _).ne' (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    have e1 : (fun t => Real.exp (-bbar) * b t ^ m / (Nat.factorial m)) =
        fun t => Real.exp (-bbar) / (Nat.factorial m : ℝ) * b t ^ m := by
      funext t
      ring
    rw [e1, summable_mul_left_iff hc] at hs
    exact hs

/-- **Proposition 10.15(b), the stationary mean.** With constant entries `b` and ending rate `τ ≠ 0`, the mean `b/τ`
is a fixed point of the recursion of `meanPresent`. -/
theorem stationary_mean (b τ : ℝ) (hτ : τ ≠ 0) : (1 - τ) * (b / τ) + b = b / τ := by
  have h : τ * (b / τ) = b := by field_simp
  linear_combination -h

/-- **Proposition 10.15(d), weeding units that wait costs the honest.** If a rule flags a waiting adversarial unit
with chance `ν ≥ κ_d`, and approximate mimicry (`Veil.mimicry_tv`) gives `ν ≤ α + d_TV` with `α` the chance of
flagging an honest unit, then `α ≥ κ_d − d_TV`. -/
theorem weeding_costs_honest (α κd dTV ν : ℝ) (hmim : ν ≤ α + dTV) (hk : κd ≤ ν) : κd - dTV ≤ α := by
  linarith

/-! ### Proposition 10.16: lines that fail together -/

/-- **Proposition 10.16(a), Fréchet.** Whatever the dependence, all three lines fail together with chance at most
the least of their chances. -/
theorem inter_three_le_min {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A B C : Set Ω) :
    μ (A ∩ B ∩ C) ≤ min (μ A) (min (μ B) (μ C)) := by
  refine le_min ?_ (le_min ?_ ?_)
  · exact measure_mono fun x hx => hx.1.1
  · exact measure_mono fun x hx => hx.1.2
  · exact measure_mono fun x hx => hx.2

/-- **Proposition 10.16(b), the beta-factor form.** With a common cause of chance `s_c` and independent failure
chances `p i` outside it, the joint chance `s_c + (1 − s_c) p₁ p₂ p₃` is at least `s_c` and at most each line's own
chance `s_c + (1 − s_c) p i`. -/
theorem beta_factor_bounds (sc p₁ p₂ p₃ : ℝ) (hsc0 : 0 ≤ sc) (hsc1 : sc ≤ 1)
    (h₁0 : 0 ≤ p₁) (h₁1 : p₁ ≤ 1) (h₂0 : 0 ≤ p₂) (h₂1 : p₂ ≤ 1) (h₃0 : 0 ≤ p₃) (h₃1 : p₃ ≤ 1) :
    sc ≤ sc + (1 - sc) * (p₁ * p₂ * p₃) ∧
      sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₁ ∧
      sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₂ ∧
      sc + (1 - sc) * (p₁ * p₂ * p₃) ≤ sc + (1 - sc) * p₃ := by
  have h1 : 0 ≤ 1 - sc := by linarith
  have hp : 0 ≤ p₁ * p₂ * p₃ := mul_nonneg (mul_nonneg h₁0 h₂0) h₃0
  have hp1 : p₁ * p₂ * p₃ ≤ p₁ := by
    have h23 : p₂ * p₃ ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h23 h₁0]
  have hp2 : p₁ * p₂ * p₃ ≤ p₂ := by
    have h13 : p₁ * p₃ ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h13 h₂0]
  have hp3 : p₁ * p₂ * p₃ ≤ p₃ := by
    have h12 : p₁ * p₂ ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h12 h₃0]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg h1 hp]
  · nlinarith [mul_le_mul_of_nonneg_left hp1 h1]
  · nlinarith [mul_le_mul_of_nonneg_left hp2 h1]
  · nlinarith [mul_le_mul_of_nonneg_left hp3 h1]

/-! ### Section 10, what the lines cost the honest -/

/-- **Costs to the honest, decaying shares.** If the `i`-th successor (`i ≥ 1`) of the `ℓ`-th lineage (`ℓ ≥ 1`), in
the order of their origin records, is given the share `δ_S / (ℓ (ℓ + 1) i (i + 1)) ≥ ε₀ > 0` (Section 10,
*Successors*), then `(ℓ i)² < δ_S / ε₀`: the `ℓ`-th lineage has fewer than `√(δ_S/ε₀)/ℓ` successors certified, and no
lineage from `√(δ_S/ε₀)` on has any. -/
theorem successors_decaying (δ ε : ℝ) (hε : 0 < ε) (ℓ i : ℕ) (hℓ : 1 ≤ ℓ) (hi : 1 ≤ i)
    (h : ε ≤ δ / ((ℓ : ℝ) * ((ℓ : ℝ) + 1) * ((i : ℝ) * ((i : ℝ) + 1)))) : ((ℓ : ℝ) * (i : ℝ)) ^ 2 < δ / ε := by
  have hl1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hl0 : (0 : ℝ) < ℓ := by linarith
  have hi0 : (0 : ℝ) < i := by linarith
  have hD : 0 < (ℓ : ℝ) * ((ℓ : ℝ) + 1) * ((i : ℝ) * ((i : ℝ) + 1)) :=
    mul_pos (mul_pos hl0 (by linarith)) (mul_pos hi0 (by linarith))
  rw [le_div_iff₀ hD] at h
  rw [lt_div_iff₀ hε]
  have e1 : 0 < (ℓ : ℝ) * i := mul_pos hl0 hi0
  have e2 : 0 ≤ (ℓ : ℝ) * ℓ * i := by positivity
  have e3 : 0 ≤ (ℓ : ℝ) * i * i := by positivity
  have hlt : ((ℓ : ℝ) * (i : ℝ)) ^ 2 < (ℓ : ℝ) * ((ℓ : ℝ) + 1) * ((i : ℝ) * ((i : ℝ) + 1)) := by
    nlinarith
  have h2 := mul_lt_mul_of_pos_right hlt hε
  linarith

/-- **Costs to the honest, even charges.** If `n` new units are each charged at least `ε₀ > 0` from `δ_S`, then
`n ≤ δ_S / ε₀`. -/
theorem successors_even (δ ε : ℝ) (hε : 0 < ε) (n : ℕ) (h : (n : ℝ) * ε ≤ δ) : (n : ℝ) ≤ δ / ε := by
  rw [le_div_iff₀ hε]
  exact h

end Veil.ThreeLines
