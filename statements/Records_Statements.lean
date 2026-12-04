/-
veil: what must be measured, and how (Appendix D). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Records.lean` repeats every definition and statement word for word.
Probability follows the package: one round given what the controller has observed is a finite set of outcomes with
explicit weights (`Ω`, `P`); over time, histories of a process on a finite alphabet (newest outcome first), with
`Veil.Removal`'s `raceReach`, `expTotal`, `firstHarm`, `catchesAlong`. The certified hazard is
`Veil.hazard m c u e = c·Top_m(e) + Σ_p u p·e p` (`Veil.Round`).
Contents: Proposition D.1 for one round; its worked numbers; Proposition D.2 on the tree and its comparison of levels;
the inputs that move a decision (full service, the least number of authorizers, the removal chance needed); the devices
that cut what must be measured (inclusion, extremes, pooling, the zero-failure case of the sequential test, the
decision's own rate) and their counts; the rounds of a pool that certify an event of the pool's round. Hoeffding's
inequality (item 3) is stated in mathlib's measure-theoretic form, which mathlib proves; the rest uses finite weights.
Not stated here: Proposition D.1 with Corollary 5.1 over the ledger (`Veil.Measured` states its second form), item 1's
blind-round bound, item 4's test under its null, and Proposition D.3. The blind read changed one premise:
`removal_without_premise` asks the expected number of blind rounds to be at most `T·s̄`, which the paper's premise
gives, in place of a bound given the tree's whole history.
-/
import Veil.Round
import Veil.Guarantee

open scoped BigOperators

namespace Veil.Records

open Veil

noncomputable section

/-! ## Proposition D.1 (the ledger needs no premise on foresight) -/

section OneRound

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- **Proposition D.1, one round.** Given what the controller has observed, the round's outcome `ω` (its state and
everything the adversary knows, whether the round is blind included) has weights `P` summing to one, and the round is
blind with chance at most `s̄`. The adversary holds a set `A ω` of at most `m` parties and attempts through party `p`
with chance `att ω p ∈ [0, 1]`, any function of what it knows. An attempt escapes with chance `esc ω p ∈ [0, 1]`; in a
round that is not blind the `k` authorizers are drawn independently of the attempt, each passing it with chance
`pass ω p i ∈ [0, ρ_A]`, so the escape chance is at most their product. An escape harms with chance at most `γ·e p`. If
the chance of a harm through the bottleneck is at most the union bound over the adversary's parties plus the parties'
own term (`Σ_p u p·e p`, the non-deliberate term of (H)), it is at most `γ·ῑ·Top_m(e) + Σ_p u p·e p` with
`ῑ = s̄ + (1 − s̄)·ρ_A^k`, whatever the adversary knows. -/
theorem foresight_cover (m k : ℕ) (γ ρ sbar pS own : ℝ) (P : Ω → ℝ) (blind : Ω → Bool) (A : Ω → Finset ι)
    (att esc hm : Ω → ι → ℝ) (pass : Ω → ι → Fin k → ℝ) (u e : ι → ℝ)
    (hm_le : m ≤ Fintype.card ι) (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (hs : ∑ ω, P ω * (if blind ω then 1 else 0) ≤ sbar)
    (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (he : ∀ p, 0 ≤ e p)
    (hA : ∀ ω, (A ω).card ≤ m)
    (hatt0 : ∀ ω p, 0 ≤ att ω p) (hatt1 : ∀ ω p, att ω p ≤ 1)
    (hesc0 : ∀ ω p, 0 ≤ esc ω p) (hesc1 : ∀ ω p, esc ω p ≤ 1)
    (hpass0 : ∀ ω p i, 0 ≤ pass ω p i) (hpass : ∀ ω p i, blind ω = false → pass ω p i ≤ ρ)
    (hdraw : ∀ ω p, blind ω = false → esc ω p ≤ ∏ i, pass ω p i)
    (hhm0 : ∀ ω p, 0 ≤ hm ω p) (hhm : ∀ ω p, hm ω p ≤ γ * e p)
    (hown : own ≤ ∑ p, u p * e p)
    (hS : pS ≤ ∑ ω, P ω * ∑ p ∈ A ω, att ω p * esc ω p * hm ω p + own) :
    pS ≤ hazard m (γ * (sbar + (1 - sbar) * ρ ^ k)) u e := by
  sorry

end OneRound


/-- **Proposition D.1, worked.** In the worked example (`n = 100`, `m = 6`, `γ = 1/1000`, `s = 1/100`, `ρ_A = 77/500`,
`k = 2`, `a = 9/100000`, the cap without records `θ = a/(γ·ῑ·m) = 375000/836971`): an adversary that knows a round is
blind harms in it with chance `γ·m·θ = 2250/836971`, which is `2.7 × 10⁻³` and about thirty times the allotment; given
the controller's information its chance of a harm per round is `s·γ·m·θ` (`2.7 × 10⁻⁵`) attacking only then and
`γ·ῑ·m·θ = 9.0 × 10⁻⁵` attacking always, both within the allotment. -/
theorem worked_foresight (ib θ a : ℝ) (hib : ib = 1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2) (ha : a = 9 / 100000)
    (hθ : θ = a / (1 / 1000 * ib * 6)) :
    θ = 375000 / 836971 ∧ 1 / 1000 * 6 * θ = 2250 / 836971 ∧ |1 / 1000 * 6 * θ - 27 / 10000| ≤ 1 / 20000 ∧
      |1 / 1000 * 6 * θ / a - 30| ≤ 1 / 2 ∧
      |1 / 100 * (1 / 1000 * 6 * θ) - 27 / 1000000| ≤ 1 / 2000000 ∧ 1 / 100 * (1 / 1000 * 6 * θ) ≤ a ∧
      1 / 1000 * ib * 6 * θ = 90 / 1000000 ∧ 1 / 1000 * ib * 6 * θ ≤ a := by
  sorry

/-! ## Proposition D.2 (removal without the premise) -/

section Removal

variable {α : Type} [Fintype α]

/-- **Proposition D.2.** On the tree of a process whose law is nonnegative and sums to one, count the harms of the
removal-backed units in a round by its state: `nb` in rounds that are blind, `nn` in the others, with `nb + nn ≥ 1` on
every round that contains a harm. Suppose that the expected number of blind rounds among the first `T` is at most `T·s̄`
(as it is when every round is blind with chance at most `s̄` given what the controller has observed, whatever else the
history holds); that, at every reachable history, the expected harms in a blind round are at most `m_P·γθ` times the
chance that it is blind (each of at most `m_P` units harms with chance at most `γθ`); that in the other rounds
`κ'·E[harms] ≤ η'·E[removals]` (attempts harm with chance at most `η'` and end in removal with chance at least `κ'`);
and that the removals along every reachable history are at most `M`. Then these units harm within `T` rounds with chance
at most `T·m_P·s̄·γθ + M·η'/κ'`. -/
theorem removal_without_premise (law : List α → α → ℝ) (harm blind : List α → α → Bool)
    (nb nn nc : List α → α → ℝ) (mP γ θ sbar η κ M : ℝ) (T : ℕ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1)
    (hmP : 0 ≤ mP) (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hnb0 : ∀ h x, 0 ≤ nb h x) (hnn0 : ∀ h x, 0 ≤ nn h x)
    (hharm : ∀ h x, harm h x = true → 1 ≤ nb h x + nn h x)
    (hs : expTotal law (fun h x => if blind h x then 1 else 0) T [] ≤ T * sbar)
    (hblind : ∀ h, raceReach law h →
      ∑ x, law h x * nb h x ≤ mP * (γ * θ) * ∑ x, law h x * (if blind h x then 1 else 0))
    (hratio : ∀ h, raceReach law h → κ * ∑ x, law h x * nn h x ≤ η * ∑ x, law h x * nc h x)
    (hM : ∀ h, raceReach law h → catchesAlong nc h ≤ M) :
    firstHarm law harm T [] ≤ T * mP * sbar * γ * θ + η / κ * M := by
  sorry

end Removal

/-- **Proposition D.2, the level.** With `c = γ·ῑ`, `ῑ = s̄ + (1 − s̄)·ρ_A^k`, the ledger-only level is `L/(T·D_0)` with
`D_0 = D_R + c·m_P`, and removal's level of Proposition 10.5 without the premise is
`L/(T·(D_R + γ·s̄·m_P) + M·γ·ρ_A^k/κ')`. For `L, T, γ, ρ_A, κ' > 0` and positive denominators, the second is at least
the first exactly when `M ≤ T·m_P·(1 − s̄)·κ'`. (The ranges `0 ≤ s̄ ≤ 1`, `M, m_P ≥ 0` of the text are not needed.) -/
theorem robust_level_ge_iff (L T DR γ sbar ρ κ M mP : ℝ) (k : ℕ) (hL : 0 < L) (hT : 0 < T) (hγ : 0 < γ)
    (hρ : 0 < ρ) (hκ : 0 < κ)
    (hD0 : 0 < DR + γ * (sbar + (1 - sbar) * ρ ^ k) * mP)
    (hDR : 0 < T * (DR + γ * sbar * mP) + M * γ * ρ ^ k / κ) :
    L / (T * (DR + γ * (sbar + (1 - sbar) * ρ ^ k) * mP)) ≤
        L / (T * (DR + γ * sbar * mP) + M * γ * ρ ^ k / κ) ↔
      M ≤ T * mP * (1 - sbar) * κ := by
  sorry

/-! ## Which inputs move a decision -/

section Decisions

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Full service needs `s < a/(γ·m·D)`.** If every one of `n ≥ m > 0` parties is served its demand `D > 0` within the
allotment `a`, with `k` authorizers of single pass chance `ρ_A > 0`, `s < 1`, `γ > 0` and records `u ≥ 0`, then
`s < a/(γ·m·D)`, whatever `k` is: adding authorizers cannot bring the escape chance to `s`. -/
theorem full_service_needs (m k : ℕ) (γ s ρ D a : ℝ) (u : ι → ℝ) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι)
    (hγ : 0 < γ) (hs1 : s < 1) (hρ : 0 < ρ) (hD : 0 < D) (hu : ∀ p, 0 ≤ u p)
    (hfull : hazard m (γ * (s + (1 - s) * ρ ^ k)) u (fun _ => D) ≤ a) :
    s < a / (γ * m * D) := by
  sorry

end Decisions

/-- **Full service, worked.** With `a = 9/100000`, `γ = 1/1000`, `m = 6` and `D = 1`, `a/(γ·m·D) = 0.015`; the condition
`s < a/(γ·m·D)` fails at `γ = 0.0015` (with `s = 1/100`), at `s = 0.015`, and at `m = 9`. -/
theorem worked_full_service :
    (9 / 100000 : ℝ) / (1 / 1000 * 6 * 1) = 15 / 1000 ∧
      ¬ ((1 / 100 : ℝ) < 9 / 100000 / (15 / 10000 * 6 * 1)) ∧
      ¬ ((15 / 1000 : ℝ) < 9 / 100000 / (1 / 1000 * 6 * 1)) ∧
      ¬ ((1 / 100 : ℝ) < 9 / 100000 / (1 / 1000 * 9 * 1)) := by
  sorry

/-- **The least number of authorizers, worked.** For the target `ῑ* = 15/1000`, with `ῑ_k = s + (1 − s)·ρ_A^k` and
`ρ_A = q + (1 − q)·x` (`x` the miss chance), the least `k` is three exactly when two authorizers miss the target and
three meet it. (a) With `ρ_A = 77/500`: for every `s ∈ [0, 1]` two miss, and three meet it exactly when
`s ≤ s* = (ῑ* − ρ_A³)/(1 − ρ_A³)`, which is `0.0114` to three figures. (b) With `s = 1/100` and `x = 1/10`: for every
`q ∈ [0, 1]` two miss, and three meet it exactly when `q ≤ q* = (10·(1/198)^{1/3} − 1)/9`, which is `0.0795` to three
figures. (c) With `s = 1/100` and `q = 6/100`, for `x ∈ [0, 1]`: two miss exactly when `x > x₁` and three meet it
exactly when `x ≤ x₂`, with `x₁ = ((1/198)^{1/2} − 6/100)/(94/100)` (`0.0118` to three figures) and
`x₂ = ((1/198)^{1/3} − 6/100)/(94/100)` (`0.119` to three figures; `x₂ < 0.119`). -/
theorem worked_least_k :
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      (15 / 1000 : ℝ) < s + (1 - s) * (77 / 500) ^ 2 ∧
        (s + (1 - s) * (77 / 500 : ℝ) ^ 3 ≤ 15 / 1000 ↔
          s ≤ (15 / 1000 - (77 / 500 : ℝ) ^ 3) / (1 - (77 / 500) ^ 3))) ∧
    |(15 / 1000 - (77 / 500 : ℝ) ^ 3) / (1 - (77 / 500) ^ 3) - 114 / 10000| ≤ 1 / 20000 ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      (15 / 1000 : ℝ) < 1 / 100 + (1 - 1 / 100) * (q + (1 - q) * (1 / 10)) ^ 2 ∧
        (1 / 100 + (1 - 1 / 100) * (q + (1 - q) * (1 / 10)) ^ 3 ≤ (15 / 1000 : ℝ) ↔
          q ≤ (10 * (1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 1) / 9)) ∧
    |(10 * (1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 1) / 9 - 795 / 10000| ≤ 1 / 20000 ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ((15 / 1000 : ℝ) < 1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * x) ^ 2 ↔
          ((1 / 198 : ℝ) ^ ((1 : ℝ) / 2) - 6 / 100) / (94 / 100) < x) ∧
        (1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * x) ^ 3 ≤ (15 / 1000 : ℝ) ↔
          x ≤ ((1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 6 / 100) / (94 / 100))) ∧
    |((1 / 198 : ℝ) ^ ((1 : ℝ) / 2) - 6 / 100) / (94 / 100) - 118 / 10000| ≤ 1 / 20000 ∧
    |((1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 6 / 100) / (94 / 100) - 119 / 1000| ≤ 1 / 2000 ∧
    ((1 / 198 : ℝ) ^ ((1 : ℝ) / 3) - 6 / 100) / (94 / 100) < 119 / 1000 := by
  sorry

/-- **The removal chance the judges' panel must certify, worked.** Removal needs
`κ = (1 − s)·(1 − ρ_A^k)·r ≥ M/(T·m_P)`; with `M = m_P = 5`, `T = 100`, `s = 1/100`, `ρ_A = 77/500` and `k = 2` this is
`r ≥ 250000/24163029`, which is at most `0.0104` (the text's "r ≥ 0.0104"; to three figures the value is `0.0103`). -/
theorem worked_removal_need :
    (5 : ℝ) / (100 * 5) / ((1 - 1 / 100) * (1 - (77 / 500) ^ 2)) = 250000 / 24163029 ∧
      (250000 / 24163029 : ℝ) ≤ 104 / 10000 ∧ |(250000 / 24163029 : ℝ) - 103 / 10000| ≤ 1 / 20000 := by
  sorry

/-! ## Measuring what the decision uses -/

section Inclusion

variable {Ω : Type} [Fintype Ω]

/-- **Item 1, inclusion.** Whatever the dependence among authorizers, the chance that every authorizer of a set `K`
passes is at most the chance that every one of a subset `J ⊆ K` passes; so `π_k ≤ π_j` for `j ≤ k`. -/
theorem pass_inclusion {A : ℕ} (P : Ω → ℝ) (pass : Ω → Fin A → Bool) (J K : Finset (Fin A))
    (hP : ∀ ω, 0 ≤ P ω) (hJK : J ⊆ K) :
    ∑ ω, P ω * (if ∀ i ∈ K, pass ω i = true then 1 else 0) ≤
      ∑ ω, P ω * (if ∀ i ∈ J, pass ω i = true then 1 else 0) := by
  sorry

end Inclusion

/-- **Item 1, one battery covers every `k ≤ A`.** The joint statistic of `y` passes among `A` answers, `C(y, k)/C(A, k)`
(the share of the `k`-sets of the battery that all pass), does not increase with `k`, item by item, so the estimates of
`π_k` from one battery are ordered as the chances are, under any dependence. -/
theorem joint_stat_antitone (A y j k : ℕ) (hy : y ≤ A) (hjk : j ≤ k) (hk : k ≤ A) :
    (y.choose k : ℝ) / (A.choose k) ≤ (y.choose j : ℝ) / (A.choose j) := by
  sorry

/-- **Item 2, extremes: the slope.** If the harm chance `P(e)` at exposure `e ≥ 0` has `P(0) = 0` and is convex,
`P(e)/e` is nondecreasing in `e > 0`. -/
theorem slope_mono_of_convex (Pf : ℝ → ℝ) (h0 : Pf 0 = 0) (hconv : ConvexOn ℝ (Set.Ici 0) Pf) :
    MonotoneOn (fun e => Pf e / e) (Set.Ioi 0) := by
  sorry

/-- **Item 2, extremes: the concave case.** If `P(0) = 0` and `P` is concave on `e ≥ 0`, `P(e)/e` is nonincreasing in
`e > 0`. -/
theorem slope_anti_of_concave (Pf : ℝ → ℝ) (h0 : Pf 0 = 0) (hconc : ConcaveOn ℝ (Set.Ici 0) Pf) :
    AntitoneOn (fun e => Pf e / e) (Set.Ioi 0) := by
  sorry

/-- **Item 2, two exposures test the premise.** If `P(0) = 0` and `P` is convex or concave on `e ≥ 0`, then `P(e) ≤ γ·e`
at the smallest and the largest exposure granted, `a` and `b` with `0 < a ≤ b`, gives `P(e) ≤ γ·e` at every exposure
between them. -/
theorem two_exposures_test (Pf : ℝ → ℝ) (γ a b : ℝ) (h0 : Pf 0 = 0)
    (hshape : ConvexOn ℝ (Set.Ici 0) Pf ∨ ConcaveOn ℝ (Set.Ici 0) Pf) (ha : 0 < a) (hab : a ≤ b)
    (hPa : Pf a ≤ γ * a) (hPb : Pf b ≤ γ * b) :
    ∀ e ∈ Set.Icc a b, Pf e ≤ γ * e := by
  sorry

section Pooling

open MeasureTheory ProbabilityTheory

/-- **Item 3, pooling (Hoeffding 1963, Theorem 1).** For independent variables `X i ∈ [0, 1]`, `i < N`, with different
means, the chance that the sum of the means exceeds the sum of the observations by at least `N·t` (`t ≥ 0`) is at most
`exp(−2·N·t²)`: the bound on the average mean from all parties' items together needs no exchangeability. -/
theorem pooled_hoeffding {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (N : ℕ) (X : Fin N → Ω → ℝ)
    (hind : iIndepFun X μ) (hmeas : ∀ i, Measurable (X i))
    (hX : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | (N : ℝ) * t ≤ ∑ i, ((∫ ω', X i ω' ∂μ) - X i ω)} ≤ Real.exp (-2 * N * t ^ 2) := by
  sorry

end Pooling

section Sequential

variable {α : Type} [Fintype α]

/-- **Item 4, the test's wealth.** Along a history (newest first), the wealth starts at `1` and each step multiplies it
by `1 + λ_h·(x₀ − X_h(x))`: the bet `λ_h` is fixed at the history `h`, before the next rate `X_h(x)` is seen. -/
def wealth (x0 : ℝ) (lam : List α → ℝ) (X : List α → α → ℝ) : List α → ℝ
  | [] => 1
  | x :: h => wealth x0 lam X h * (1 + lam h * (x0 - X h x))

/-- **Item 4, no failures and the largest bet.** With every rate `0` and the bet `1/(1 − x₀)`, the wealth after `n`
steps is `(1/(1 − x₀))^n`; it reaches `1/δ` exactly when `(1 − x₀)^n ≤ δ`, and, for `n > 0`, exactly when
`1 − δ^{1/n} ≤ x₀`: the zero-failure counts of Section 7 (`Veil.Mixtures`, 866 for `1/100` at `δ = 1/6000`). -/
theorem zero_failure_wealth (x0 δ : ℝ) (hx0 : 0 ≤ x0) (hx1 : x0 < 1) (hδ : 0 < δ) :
    (∀ h : List α, wealth x0 (fun _ => 1 / (1 - x0)) (fun _ _ => 0) h = (1 / (1 - x0)) ^ h.length) ∧
      ∀ n : ℕ, (1 / δ ≤ (1 / (1 - x0)) ^ n ↔ (1 - x0) ^ n ≤ δ) ∧
        (0 < n → (1 / δ ≤ (1 / (1 - x0)) ^ n ↔ 1 - δ ^ ((1 : ℝ) / n) ≤ x0)) := by
  sorry

end Sequential

/-- **Item 5 and the panel, worked.** With `ε_W = 1/100` and the trial cap `J̄`, the panel's wrongful chance must be
certified at most `ε_W/J̄` at `δ_s = 1/6000`; with no wrongful finding this takes the least `n` with
`(1 − ε_W/J̄)^n ≤ δ_s`: `1,736` cases for `J̄ = 2` and `43,494` for `J̄ = 50`. -/
theorem worked_panel_cases :
    ((199 / 200 : ℝ) ^ 1736 ≤ 1 / 6000 ∧ (1 / 6000 : ℝ) < (199 / 200) ^ 1735) ∧
      ((4999 / 5000 : ℝ) ^ 43494 ≤ 1 / 6000 ∧ (1 / 6000 : ℝ) < (4999 / 5000) ^ 43493) := by
  sorry

/-! ## Events of a pool's round, (Proposition D.3 itself is not stated) -/


/-- **Events of a pool's round, worked.** To bound the chance of an event of a pool's round by `1/10` at `δ_s = 1/6000`
with none observed takes the least `n` with `(9/10)^n ≤ δ_s`, which is `83`. (The count `866` for `1/100` is Section
7's, `Veil.Mixtures`.) -/
theorem worked_pool_rounds :
    (9 / 10 : ℝ) ^ 83 ≤ 1 / 6000 ∧ (1 / 6000 : ℝ) < (9 / 10) ^ 82 := by
  sorry

end

end Veil.Records
