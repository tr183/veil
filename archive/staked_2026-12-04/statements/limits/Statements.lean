/-
Limits stated as theorems: the statements, each with sorry, for a blind check.
The proofs are in Limits/Proofs.lean; Audit.lean pins each proved theorem to the statement here.
-/
import Limits.Defs

namespace AfS.Limits

open Finset MeasureTheory

/-! ## 1. The identification limit -/

/-- **Identification limit.** For every assay length `n` and every line `c` in (0, 1) there are two
finitely supported mixing laws on [0, 1] under which the law of the count and the law of the whole
outcome sequence are identical, while the bad shares differ by exactly `C(n, ⌊n/2⌋)/2^n`. -/
theorem identification_limit (n : ℕ) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ μ ν : MixLaw,
      (∀ k, countLaw μ n k = countLaw ν n k) ∧
      (∀ s : Fin n → Bool, seqLaw μ n s = seqLaw ν n s) ∧
      badShare μ c - badShare ν c = (n.choose (n / 2) : ℝ) / 2 ^ n ∧
      badShare μ c ≠ badShare ν c := by
  sorry

/-- **The general construction.** Points `x_j = c + (j - m) h`, `j = 0, …, n + 1`, equally spaced
in [0, 1], with `x_{m-1} < c = x_m`, so that the bad points are `j ≥ m`; weights `C(n+1, j)/2^n` on
even `j` for `μ` and on odd `j` for `ν`. The laws of count and sequence agree; each bad share is the
weight on `j ≥ m`, and they differ by `(-1)^m C(n, m - 1)/2^n`. -/
theorem identification_construction (n m : ℕ) (c h : ℝ) (hh : 0 < h) (hm1 : 1 ≤ m)
    (hmn : m ≤ n + 1) (hlo : 0 ≤ c - m * h) (hhi : c + ((n + 1 : ℕ) - m) * h ≤ 1) :
    ∃ μ ν : MixLaw,
      (∀ p, μ.w p = ∑ j ∈ range (n + 2),
          if p = c + ((j : ℝ) - m) * h ∧ Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0) ∧
      (∀ p, ν.w p = ∑ j ∈ range (n + 2),
          if p = c + ((j : ℝ) - m) * h ∧ ¬ Even j then ((n + 1).choose j : ℝ) / 2 ^ n else 0) ∧
      (∀ k, countLaw μ n k = countLaw ν n k) ∧
      (∀ s : Fin n → Bool, seqLaw μ n s = seqLaw ν n s) ∧
      badShare μ c = ∑ j ∈ range (n + 2),
          (if Even j ∧ m ≤ j then ((n + 1).choose j : ℝ) / 2 ^ n else 0) ∧
      badShare ν c = ∑ j ∈ range (n + 2),
          (if ¬ Even j ∧ m ≤ j then ((n + 1).choose j : ℝ) / 2 ^ n else 0) ∧
      badShare μ c - badShare ν c = (-1 : ℝ) ^ m * ((n.choose (m - 1) : ℝ) / 2 ^ n) := by
  sorry

/-- **The worked instance** (n = 200, c = 0.20): points `(100 + j)/1000`, `j = 0, …, 201`, weights
`C(201, j)/2^200` on even `j` (μ) and odd `j` (ν). Same count and sequence laws; the bad shares are
exact rationals, 0.58396481278… and 0.52817423950…, and differ by `C(200, 99)/2^200`. -/
theorem identification_instance_200 :
    ∃ μ ν : MixLaw,
      (∀ p, μ.w p = ∑ j ∈ range 202,
          if p = ((100 + j : ℕ) : ℝ) / 1000 ∧ Even j then ((201).choose j : ℝ) / 2 ^ 200 else 0) ∧
      (∀ p, ν.w p = ∑ j ∈ range 202,
          if p = ((100 + j : ℕ) : ℝ) / 1000 ∧ ¬ Even j then ((201).choose j : ℝ) / 2 ^ 200 else 0) ∧
      (∀ k, countLaw μ 200 k = countLaw ν 200 k) ∧
      (∀ s : Fin 200 → Bool, seqLaw μ 200 s = seqLaw ν 200 s) ∧
      badShare μ (1 / 5) = (938395274166559928022400141716733446440437543882977677003348 : ℝ) / 2 ^ 200 ∧
      badShare ν (1 / 5) = (848743279457546778353683134709323383198353791729103086071348 : ℝ) / 2 ^ 200 ∧
      badShare μ (1 / 5) - badShare ν (1 / 5) = ((200).choose 99 : ℝ) / 2 ^ 200 ∧
      (0.5839648127 : ℝ) < badShare μ (1 / 5) ∧ badShare μ (1 / 5) < 0.5839648128 ∧
      (0.5281742395 : ℝ) < badShare ν (1 / 5) ∧ badShare ν (1 / 5) < 0.5281742396 := by
  sorry

/-- **No estimator can do better than a coin between the two.** With the two laws of
`identification_limit`, every estimator from `m` artifacts, for every `m`, misses by at least half
the gap `δ = C(n, ⌊n/2⌋)/2^n` with chance at least 1/2 under one of them. -/
theorem identification_minimax (n : ℕ) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ μ ν : MixLaw,
      (∀ s : Fin n → Bool, seqLaw μ n s = seqLaw ν n s) ∧
      badShare μ c - badShare ν c = (n.choose (n / 2) : ℝ) / 2 ^ n ∧
      ∀ (T : Estimator n) (m : ℕ),
        missProb T μ c ((n.choose (n / 2) : ℝ) / 2 ^ (n + 1)) m +
        missProb T ν c ((n.choose (n / 2) : ℝ) / 2 ^ (n + 1)) m ≥ 1 := by
  sorry

/-- **Corollary: no consistent estimator.** Under a fixed `n`-case assay, no estimator from
independent artifacts is consistent for the bad share under every finitely supported mixing law. -/
theorem no_consistent_estimator (n : ℕ) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    ¬ ∃ T : Estimator n, ∀ μ : MixLaw, Consistent T μ c := by
  sorry

/-- Sanity: the sequence law is a probability law on the `2^n` outcome sequences. -/
theorem seqLaw_isProb (μ : MixLaw) (n : ℕ) :
    (∀ s, 0 ≤ seqLaw μ n s) ∧ ∑ s : Fin n → Bool, seqLaw μ n s = 1 := by
  sorry

/-- Equal sequence laws give equal laws of the data from any number `m` of independent artifacts. -/
theorem dataLaw_eq (μ ν : MixLaw) (n : ℕ) (h : ∀ s : Fin n → Bool, seqLaw μ n s = seqLaw ν n s)
    (m : ℕ) (x : Fin m → Fin n → Bool) : dataLaw μ n m x = dataLaw ν n m x := by
  sorry

/-- Sanity: the data law is a probability law on the `2^(nm)` data sets. -/
theorem dataLaw_isProb (μ : MixLaw) (n m : ℕ) :
    (∀ x, 0 ≤ dataLaw μ n m x) ∧ ∑ x : Fin m → Fin n → Bool, dataLaw μ n m x = 1 := by
  sorry

/-- Sanity: the count law is a probability law on `0, …, n`. -/
theorem countLaw_isProb (μ : MixLaw) (n : ℕ) :
    (∀ k, 0 ≤ countLaw μ n k) ∧ ∑ k ∈ range (n + 1), countLaw μ n k = 1 := by
  sorry

/-! ## 2. Paper II, Proposition 16 -/

/-- **Proposition 16, a deterministic rule.** `P_H`, `P_S`: the laws of everything observable
before a decision (any measurable space of records, audits chosen adaptively included) for a sound
configuration and for one with an undetectable defect. For every measurable rule `admit`,
`P_S(admit) ≥ P_H(admit) − TV(P_H, P_S)`. -/
theorem prop16 {Ω : Type*} [MeasurableSpace Ω] (PH PS : Measure Ω)
    [IsProbabilityMeasure PH] [IsProbabilityMeasure PS]
    (admit : Set Ω) (hA : MeasurableSet admit) :
    (PS admit).toReal ≥ (PH admit).toReal - tv PH PS := by
  sorry

/-- **Proposition 16, a randomized rule.** The rule also reads a seed drawn from `ρ` apart from
the configuration. The bound holds with the total variation of the records alone. -/
theorem prop16_randomized {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (PH PS : Measure Ω) [IsProbabilityMeasure PH] [IsProbabilityMeasure PS]
    (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (admit : Set (Ω × Θ)) (hA : MeasurableSet admit) :
    ((PS.prod ρ) admit).toReal ≥ ((PH.prod ρ) admit).toReal - tv PH PS := by
  sorry

/-- **Proposition 16, records alike.** When the total variation is 0, every rule, randomized or not,
admits both with the same chance (no measurability of the rule is needed here: the laws are equal). -/
theorem prop16_alike {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (PH PS : Measure Ω) [IsProbabilityMeasure PH] [IsProbabilityMeasure PS]
    (ρ : Measure Θ) [IsProbabilityMeasure ρ] (hEq : tv PH PS = 0)
    (admit : Set (Ω × Θ)) :
    (PS.prod ρ) admit = (PH.prod ρ) admit := by
  sorry

/-- Sanity: total variation lies in [0, 1] and is 0 between a law and itself. -/
theorem tv_bounds {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    0 ≤ tv P Q ∧ tv P Q ≤ 1 ∧ tv P P = 0 := by
  sorry

/-! ## 3. Paper II, Proposition 17 -/

/-- Sanity: one round of the chain is a probability law on `0, …, N`. -/
theorem step_isProb (N : ℕ) (d γ μ : ℝ) (hd : 0 ≤ d ∧ d ≤ 1) (hγ : 0 ≤ γ ∧ γ ≤ 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (n : ℕ) (hn : n ≤ N) :
    (∀ m, 0 ≤ step N d γ μ n m) ∧ ∑ m ∈ range (N + 1), step N d γ μ n m = 1 := by
  sorry

/-- **Proposition 17, one stationary law (existence).** For `0 < d ≤ 1`, `0 ≤ γ ≤ 1`, `0 < μ < 1`
the chain has a stationary law on `0, …, N`. -/
theorem prop17_stationary_exists (N : ℕ) (d γ μ : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hμ : 0 < μ ∧ μ < 1) :
    ∃ π : ℕ → ℝ, Stationary N d γ μ π ∧ ∀ n, N < n → π n = 0 := by
  sorry

/-- **Proposition 17, one stationary law (uniqueness).** Two stationary laws agree on `0, …, N`. -/
theorem prop17_stationary_unique (N : ℕ) (d γ μ : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hμ : 0 < μ ∧ μ < 1) (π π' : ℕ → ℝ)
    (hπ : Stationary N d γ μ π) (hπ' : Stationary N d γ μ π') :
    ∀ n ≤ N, π n = π' n := by
  sorry

/-- **Proposition 17, (14).** The mean step of the count from `n ≤ N` carriers is
`μ(N − n) − (1 − μ)ψ(n)`. -/
theorem prop17_drift (N : ℕ) (d γ μ : ℝ) (n : ℕ) (hn : n ≤ N) :
    nextMean N d γ μ n - n = μ * (N - n) - (1 - μ) * psi γ d n := by
  sorry

/-- **Proposition 17, (15).** For `N ≥ 1`, `0 < d ≤ 1`, `0 < μ < 1`, `0 ≤ γ ≤ 1`, a count drawn
from any stationary law of the chain has mean share between the two bounds. -/
theorem prop17_bounds (N : ℕ) (hN : 1 ≤ N) (d γ μ : ℝ) (hd : 0 < d ∧ d ≤ 1)
    (hγ : 0 ≤ γ ∧ γ ≤ 1) (hμ : 0 < μ ∧ μ < 1) (π : ℕ → ℝ) (hπ : Stationary N d γ μ π) :
    μ / (μ + (1 - μ) * (γ + (1 - γ) * d)) ≤ (∑ n ∈ range (N + 1), π n * n) / N ∧
    (∑ n ∈ range (N + 1), π n * n) / N ≤ μ / (μ + (1 - μ) * d) := by
  sorry

end AfS.Limits
