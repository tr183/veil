/-
Limits stated as theorems (part 4 of the math-first program), definitions.

1. Identification. An artifact has violation probability p in [0, 1] and is bad when p ≥ c.
   An assay runs n cases, independent Bernoulli(p) given p. Artifacts come from a mixing law
   on [0, 1], here finitely supported.
2. Paper II, Proposition 16: total variation and the chance of admitting.
3. Paper II, Proposition 17: the follow-up chain of §11.
No sorry here: every definition is complete.
-/
import Mathlib

namespace AfS.Limits

open Finset

/-! ## 1. Mixing laws and the assay -/

/-- A finitely supported probability law on [0, 1]: weight `w p` on the point `p`. -/
structure MixLaw where
  w : ℝ →₀ ℝ
  nonneg : ∀ p, 0 ≤ w p
  total : w.sum (fun _ a => a) = 1
  inUnit : ∀ p ∈ w.support, 0 ≤ p ∧ p ≤ 1

/-- The law of one artifact's whole outcome sequence over an `n`-case assay:
`Pr(s) = ∑_p w(p) ∏_i (p if case i violates, else 1 - p)`. -/
noncomputable def seqLaw (μ : MixLaw) (n : ℕ) (s : Fin n → Bool) : ℝ :=
  μ.w.sum (fun p a => a * ∏ i, (if s i then p else 1 - p))

/-- The law of the number of violations among the `n` cases:
`Pr(K = k) = ∑_p w(p) C(n, k) p^k (1 - p)^(n - k)`. -/
noncomputable def countLaw (μ : MixLaw) (n k : ℕ) : ℝ :=
  μ.w.sum (fun p a => a * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)))

/-- The bad share: the weight on `p ≥ c`. -/
noncomputable def badShare (μ : MixLaw) (c : ℝ) : ℝ :=
  μ.w.sum (fun p a => if c ≤ p then a else 0)

/-- The law of the data from `m` artifacts drawn independently from `μ`, each run through
the same `n`-case assay: the product of the sequence laws. -/
noncomputable def dataLaw (μ : MixLaw) (n m : ℕ) (x : Fin m → Fin n → Bool) : ℝ :=
  ∏ i, seqLaw μ n (x i)

/-- An estimator of the bad share: for each number `m` of artifacts, a function of their
`m` outcome sequences. -/
abbrev Estimator (n : ℕ) := (m : ℕ) → (Fin m → Fin n → Bool) → ℝ

/-- Under `μ`, the chance that the estimate from `m` artifacts misses the bad share by `ε` or more. -/
noncomputable def missProb {n : ℕ} (T : Estimator n) (μ : MixLaw) (c ε : ℝ) (m : ℕ) : ℝ :=
  ∑ x : Fin m → Fin n → Bool, if ε ≤ |T m x - badShare μ c| then dataLaw μ n m x else 0

/-- Consistency of `T` for the bad share under `μ`: for every `ε > 0` the chance of missing
by `ε` or more tends to 0 as the number of artifacts grows. -/
def Consistent {n : ℕ} (T : Estimator n) (μ : MixLaw) (c : ℝ) : Prop :=
  ∀ ε > 0, Filter.Tendsto (fun m => missProb T μ c ε m) Filter.atTop (nhds 0)

/-! ## 2. Total variation -/

open MeasureTheory

/-- Total variation distance: the largest difference in the chance of one measurable event. -/
noncomputable def tv {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) : ℝ :=
  ⨆ A : {A : Set Ω // MeasurableSet A}, |(P A.1).toReal - (Q A.1).toReal|

/-! ## 3. The follow-up chain of Paper II, §11 -/

/-- Binomial probabilities: `bin n q k = C(n, k) q^k (1 - q)^(n - k)`. -/
noncomputable def bin (n : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k)

/-- ψ(n) = γ n [1 − (1 − d)^n] + (1 − γ) d n. -/
noncomputable def psi (γ d : ℝ) (n : ℕ) : ℝ :=
  γ * n * (1 - (1 - d) ^ n) + (1 - γ) * d * n

/-- Chance that the follow-up retires `z` of the `n - y` carriers not found, given `y` found:
none if `y = 0`, otherwise each independently with chance γ. -/
noncomputable def follow (γ : ℝ) (n y z : ℕ) : ℝ :=
  if y = 0 then (if z = 0 then 1 else 0) else bin (n - y) γ z

/-- One round of the chain on `N` roles, from `n` carriers to `m`: `y ~ Bin(n, d)` are found and
retired; if `y ≥ 1`, `z` more of the remaining `n - y` are retired, each with chance γ; then each
of the `N - r` non-carriers, `r = n - y - z`, comes to carry the defect with chance μ (`w` of them). -/
noncomputable def step (N : ℕ) (d γ μ : ℝ) (n m : ℕ) : ℝ :=
  ∑ y ∈ range (n + 1), bin n d y *
    ∑ z ∈ range (n - y + 1), follow γ n y z *
      ∑ w ∈ range (N - (n - y - z) + 1),
        bin (N - (n - y - z)) μ w * (if n - y - z + w = m then 1 else 0)

/-- The mean of the next count, given `n` now. -/
noncomputable def nextMean (N : ℕ) (d γ μ : ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ range (N + 1), step N d γ μ n m * m

/-- A law `π` on the counts `0, …, N` is stationary for the chain. -/
def Stationary (N : ℕ) (d γ μ : ℝ) (π : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ π n) ∧ (∑ n ∈ range (N + 1), π n = 1) ∧
  ∀ m ∈ range (N + 1), ∑ n ∈ range (N + 1), π n * step N d γ μ n m = π m

end AfS.Limits
