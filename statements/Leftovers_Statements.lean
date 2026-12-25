/-
veil: W20, the leftovers of the statistics of certification and of release 20 (the removal counts of Section S10's
measurement 6, the judges' error at which removal stops paying and the shape of the two levels in Section S10, the
Neyman-Pearson step of the power minima in Section 7, the menu table of the catalog's Section 3.4, Proposition S7.1 at a
zero floor and with unbounded demand, Propositions S10.1 and S10.2 in a finite model with an adaptive adversary, the race
summed over its chains and the confidence level's existence from a compact set of plans in Section 10). STATEMENTS, 5
December 2026.
Every proof here is `sorry`. The proof file `Veil/Leftovers.lean` repeats every statement word for word; its helper
lemmas and helper definitions (docstrings beginning `(helper)`) are not repeated here.
Counts that need logarithms are decided in natural numbers: the KL statistic of a count is the logarithm of a ratio of
whole numbers, and binomial tails are carried rounded down and up as in `Veil.MeasuredIII` (`cdfLo`, `cdfHi`), checked
by `decide +kernel`. The stochastic statements are proved on finite outcome spaces over a finite horizon, with the
adversary's choices functions of what it knows; each section's docstrings say what the finite model leaves out.
Reused here: `Veil.MeasuredIII` (binomial bounds, the exact test's power), `Veil.Panels3.binTail`, `Veil.Tiers`,
`Veil.Measured` and `Veil.Records` (the ledger and removal statements), `Veil.Guarantee2` (the race and the level).
-/
import Veil.MeasuredIII
import Veil.Panels3
import Veil.Tiers
import Veil.Measured
import Veil.Records
import Veil.Guarantee2

open scoped BigOperators

namespace Veil.Leftovers

section PartA

open Veil.MeasuredIII

noncomputable section

/-! ## Item C7-57: the cases a red team needs to certify the removal chance (Section S10, measurement 6)

`examples/extra_counts.py`, part 1. Removal beats the ledger in the worked example only if the removal chance `r` of the
least incriminating class is at least `M/(T m_P (1 − ι₂)) = 250000/24163029 ≈ 0.01035`. A red team runs `n` guilty
cases of that class; `y` of them end in removal. The rate is certified at least that need when the KL lower confidence
bound at level `δ_s = 1/6000` is at least it: every rate `μ < p` below the observed share is excluded,
`n·KL(y/n ‖ μ) > ln(1/δ_s)`. The count a true chance needs is the least `n` at which the test certifies with chance at
least `0.8`. Every count below it is checked: the test's threshold is computed in natural numbers (the KL statistic is
the logarithm of a ratio of whole numbers) and the binomial tail is rounded down and up in units of `b^n/2^700`
(`Veil.MeasuredIII.cdfLo`, `cdfHi`), decided by the kernel. -/

/-- (definition) The Kullback–Leibler divergence of a Bernoulli law with mean `μ` from one with mean `x`:
`KL(x ‖ μ) = x ln(x/μ) + (1 − x) ln((1 − x)/(1 − μ))` (with `0 · ln 0 = 0`, as `Real.log 0 = 0`). -/
def klDiv (x μ : ℝ) : ℝ := x * Real.log (x / μ) + (1 - x) * Real.log ((1 - x) / (1 - μ))

/-- (definition) The KL test of `extra_counts.py`: `y` removals in `n` cases certify the removal chance at least `p`
at level `δ` when the KL lower confidence bound `inf {μ ≤ y/n : n·KL(y/n ‖ μ) ≤ ln(1/δ)}` is at least `p`, that is,
when `p ≤ y/n` and every rate `μ ∈ (0, p)` is excluded. -/
def klCertifies (n y : ℕ) (p δ : ℝ) : Prop :=
  p ≤ (y : ℝ) / n ∧ ∀ μ : ℝ, 0 < μ → μ < p → Real.log (1 / δ) < n * klDiv ((y : ℝ) / n) μ

open Classical in
/-- (definition) The power of the KL test at `n` cases: the chance, when each case ends in removal independently with
chance `r`, that the count certifies the removal chance at least `p` at level `δ`. -/
def klPower (n : ℕ) (p δ r : ℝ) : ℝ :=
  ∑ y ∈ Finset.range (n + 1), if klCertifies n y p δ then (n.choose y : ℝ) * r ^ y * (1 - r) ^ (n - y) else 0

/-- (definition) The removal chance the worked example needs, `M/(T m_P (1 − ι₂))` with `M = 5`, `T = 100`,
`m_P = 5`, `ι₂ = s + (1 − s)ρ²`, `ρ = q + (1 − q)·miss`, `s = 1/100`, `q = 6/100`, miss `1/10`. -/
def remNeed : ℝ :=
  5 / (100 * 5 * (1 - (1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 2)))

/-- The need is `250000/24163029`, printed `0.01035`. -/
theorem remNeed_eq : remNeed = 250000 / 24163029 ∧ (1034 / 100000 : ℝ) < remNeed ∧ remNeed < 1035 / 100000 := by
  sorry

/-- **The KL test in closed form.** For `0 < p < 1`, `0 < δ < 1`, `n > 0` and `y ≤ n`: the count certifies the rate at
least `p` exactly when `p ≤ y/n` and `n·KL(y/n ‖ p) ≥ ln(1/δ)`. -/
theorem klCertifies_iff (n y : ℕ) {p δ : ℝ} (hn : 0 < n) (hy : y ≤ n) (hp0 : 0 < p) (hp1 : p < 1) :
    klCertifies n y p δ ↔ p ≤ (y : ℝ) / n ∧ Real.log (1 / δ) ≤ n * klDiv ((y : ℝ) / n) p := by
  sorry

/-! ### The checks in whole numbers -/

/-! ### The data and the scans

For each count `n` from `1` to `3,579`, the datum `u` is the largest count of removals that does not certify the need
(`n` itself when none certifies). It does not depend on the true chance, so one list serves `18/25`, `1/10` and `1/50`.
The test is that of `examples/extra_counts.py`, part 1. Lean checks the list below and takes nothing from the script. -/

/-- **Measurement 6 of Section S10, the cases a red team needs (`examples/extra_counts.py`).** With the need
`r ≥ M/(T m_P (1 − ι₂)) = 250000/24163029` certified by the KL lower confidence bound at `δ_s = 1/6000`, and power
`0.8`: at a true removal chance `1/10`, `101` cases suffice and no fewer do; at `1/50`, `3,580` cases suffice and no
fewer do, and the script's `3,645` suffices too but is not the least. -/
theorem worked_removal_cases :
    (4 / 5 ≤ klPower 101 remNeed (1 / 6000) (1 / 10) ∧ ∀ n < 101, klPower n remNeed (1 / 6000) (1 / 10) < 4 / 5) ∧
    (4 / 5 ≤ klPower 3580 remNeed (1 / 6000) (1 / 50) ∧ ∀ n < 3580, klPower n remNeed (1 / 6000) (1 / 50) < 4 / 5) ∧
    4 / 5 ≤ klPower 3645 remNeed (1 / 6000) (1 / 50) := by
  sorry

/-- **The five planted guilty cases of measurement 1 (`examples/extra_counts.py`).** At a true removal chance `0.72`
(the worked power), `5` cases certify the need with chance at least `0.8`, and no fewer do. -/
theorem worked_removal_five :
    4 / 5 ≤ klPower 5 remNeed (1 / 6000) (18 / 25) ∧ ∀ n < 5, klPower n remNeed (1 / 6000) (18 / 25) < 4 / 5 := by
  sorry

end

end PartA

section PartB

noncomputable section

open Veil.Panels3 (binTail thrTail thrTail_eq_zero thrTail_mem thrTail_mono thrTail_antitone)

/-! ## Part B. The two levels of supplement Section S10 ("Which inputs move a decision"; `examples/decisions.py`,
`examples/sensitivity.py`, `examples/sensitivity_bounds.py`)

The judges' panel is the most powerful threshold panel of at most `K` judges (find at `t` or more of `k`) whose wrongful
chance `s_J + (1 − s_J) P(Bin(k, q_J) ≥ t)` is at most `ε_W/J̄`, with the trial cap `J̄ = ⌊ε_W/(2 s_J)⌋` (even charges
`2 s_J`); its power is `(1 − s_J) P(Bin(k, π_J) ≥ t)` with `π_J = (1 − q) d_J`, and `0` when no panel qualifies or
`J̄ = 0`. `P(Bin(k, p) ≥ t)` is `Veil.Panels3.binTail`. Then `κ = (1 − ῑ_2) π_A g`, the ledger-only level is
`min(L/(T(γῑ_2 m + U)), 1)` and the level with removal `min(L/(T(γῑ_2 + U) + Mγῑ_2/κ), 1)` (`0` when `κ = 0`), as in
`examples/sensitivity_bounds.py`, `utilities`. -/

/-- **The escape chance at two authorizers,** `ῑ_2 = s + (1 − s)ρ_A^2` with `ρ_A = q + (1 − q)·miss`. -/
def iotaTwo (s q miss : ℝ) : ℝ := s + (1 - s) * (q + (1 - q) * miss) ^ 2

/-- **The trial cap under even charges,** `J̄ = ⌊ε_W/(2 s_J)⌋`. -/
def trialCapW (epsW sJ : ℝ) : ℕ := ⌊epsW / (2 * sJ)⌋₊

/-- **The panels of at most `K` judges,** pairs `(k, t)` (the pairs with `t = 0` or `t > k` count for nothing). -/
def panelGrid (K : ℕ) : Finset (ℕ × ℕ) := Finset.range (K + 1) ×ˢ Finset.range (K + 1)

/-- **A panel's worth:** its power `(1 − s_J) P(Bin(k, π_J) ≥ t)` if `1 ≤ t ≤ k` and its wrongful chance
`s_J + (1 − s_J) P(Bin(k, q_J) ≥ t)` is at most `ε_W/J̄`, and `0` otherwise. -/
def panelValue (epsW sJ qJ piJ : ℝ) (kt : ℕ × ℕ) : ℝ :=
  if 1 ≤ kt.2 ∧ kt.2 ≤ kt.1 ∧ sJ + (1 - sJ) * binTail kt.1 qJ kt.2 ≤ epsW / trialCapW epsW sJ
  then (1 - sJ) * binTail kt.1 piJ kt.2 else 0

/-- **The judges' power `g`** (`examples/decisions.py`, `best_panel`; `examples/sensitivity.py`, `power`): the largest
worth over the panels of at most `K` judges, and `0` when the trial cap is `0`. -/
def bestPowerW (K : ℕ) (epsW sJ qJ piJ : ℝ) : ℝ :=
  if trialCapW epsW sJ = 0 then 0 else
    (panelGrid K).sup' ⟨(0, 0), by simp [panelGrid]⟩ (panelValue epsW sJ qJ piJ)

/-- **The removal chance** `κ = (1 − ῑ_2) π_A g`, with the judges' pass chance `π_J = (1 − q) d_J`. -/
def kappaR (K : ℕ) (epsW s q miss qJ dJ sJ piA : ℝ) : ℝ :=
  (1 - iotaTwo s q miss) * piA * bestPowerW K epsW sJ qJ ((1 - q) * dJ)

/-- **The common level with the ledger alone,** `min(L/(T(γῑ_2 m + U)), 1)`. -/
def levelLedger (L T γ m U s q miss : ℝ) : ℝ := min (L / (T * (γ * iotaTwo s q miss * m + U))) 1

/-- **The common level with removal,** `min(L/(T(γῑ_2 + U) + Mγῑ_2/κ), 1)` when `κ > 0`, and `0` when `κ = 0`. -/
def levelRemoval (L T γ M U : ℝ) (K : ℕ) (epsW s q miss qJ dJ sJ piA : ℝ) : ℝ :=
  if 0 < kappaR K epsW s q miss qJ dJ sJ piA then
    min (L / (T * (γ * iotaTwo s q miss + U) +
      M * (γ * iotaTwo s q miss) / kappaR K epsW s q miss qJ dJ sJ piA)) 1
  else 0

/-! ### Helpers: monotonicity of the parts -/

/-! ### B7-57: the shape of the two levels -/

/-- **The ledger-only level falls as `s`, `q` or the miss chance rises (supplement Section S10, after the bins;
`examples/sensitivity_bounds.py`, part D).** For chances in `[0, 1]`, `L ≥ 0`, `T > 0`, `γ ≥ 0`, `m ≥ 0` and records
`U > 0`. The level has no argument for `f`, the honest refusal chance: `f` enters it nowhere. -/
theorem levelLedger_antitone {L T γ m U s s' q q' mi mi' : ℝ} (hL : 0 ≤ L) (hT : 0 < T) (hγ : 0 ≤ γ) (hm : 0 ≤ m)
    (hU : 0 < U) (hs0 : 0 ≤ s) (hss : s ≤ s') (hs1 : s' ≤ 1) (hq0 : 0 ≤ q) (hqq : q ≤ q') (hq1 : q' ≤ 1)
    (hm0 : 0 ≤ mi) (hmm : mi ≤ mi') (hm1 : mi' ≤ 1) :
    levelLedger L T γ m U s' q' mi' ≤ levelLedger L T γ m U s q mi := by
  sorry

/-- **The level with removal falls as `s`, `q` or the miss chance rises (supplement Section S10, after the bins).** For
chances in `[0, 1]`, `L, M, π_A ≥ 0`, `T > 0`, `γ ≥ 0`, `U > 0` and any panel limit `K` and budget `ε_W`. `q` enters
twice: through `ῑ_2` and through the judges' pass chance `π_J = (1 − q) d_J`. The level has no argument for `f`. -/
theorem levelRemoval_antitone_s_q_miss {L T γ M U : ℝ} {K : ℕ} {epsW s s' q q' mi mi' qJ dJ sJ piA : ℝ}
    (hL : 0 ≤ L) (hT : 0 < T) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hU : 0 < U)
    (hs0 : 0 ≤ s) (hss : s ≤ s') (hs1 : s' ≤ 1) (hq0 : 0 ≤ q) (hqq : q ≤ q') (hq1 : q' ≤ 1)
    (hm0 : 0 ≤ mi) (hmm : mi ≤ mi') (hm1 : mi' ≤ 1) (hd0 : 0 ≤ dJ) (hd1 : dJ ≤ 1) (hsJ1 : sJ ≤ 1)
    (hpiA : 0 ≤ piA) :
    levelRemoval L T γ M U K epsW s' q' mi' qJ dJ sJ piA ≤ levelRemoval L T γ M U K epsW s q mi qJ dJ sJ piA := by
  sorry

/-- **The level with removal rises with the judges' power `d_J` and the referral chance `π_A` (supplement Section S10,
after the bins).** For `d_J ≤ d_J'` in `[0, 1]`, `0 ≤ π_A ≤ π_A'`, `q ∈ [0, 1]` and `ῑ_2 ≤ 1`. The ledger-only level has
no argument for either. -/
theorem levelRemoval_monotone_dJ_piA {L T γ M U : ℝ} {K : ℕ} {epsW s q mi qJ dJ dJ' sJ piA piA' : ℝ}
    (hL : 0 ≤ L) (hT : 0 < T) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hU : 0 < U)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hm0 : 0 ≤ mi) (hm1 : mi ≤ 1)
    (hd0 : 0 ≤ dJ) (hdd : dJ ≤ dJ') (hd1 : dJ' ≤ 1) (hsJ1 : sJ ≤ 1) (ha0 : 0 ≤ piA) (haa : piA ≤ piA') :
    levelRemoval L T γ M U K epsW s q mi qJ dJ sJ piA ≤ levelRemoval L T γ M U K epsW s q mi qJ dJ' sJ piA' := by
  sorry

/-- **Between changes of the trial cap, the level with removal falls as `s_J` rises (supplement Section S10, after the
bins).** For `s_J ≤ s_J' ≤ 1` with the same cap `⌊ε_W/(2 s_J)⌋ = ⌊ε_W/(2 s_J')⌋`; across a change of the cap the
budget per trial `ε_W/J̄` jumps and the level can rise. -/
theorem levelRemoval_antitone_sJ {L T γ M U : ℝ} {K : ℕ} {epsW s q mi qJ dJ sJ sJ' piA : ℝ}
    (hL : 0 ≤ L) (hT : 0 < T) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hU : 0 < U)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hm0 : 0 ≤ mi) (hm1 : mi ≤ 1)
    (hd0 : 0 ≤ dJ) (hd1 : dJ ≤ 1) (hqJ0 : 0 ≤ qJ) (hqJ1 : qJ ≤ 1) (ha0 : 0 ≤ piA)
    (hss : sJ ≤ sJ') (hsJ1 : sJ' ≤ 1) (hcap : trialCapW epsW sJ = trialCapW epsW sJ') :
    levelRemoval L T γ M U K epsW s q mi qJ dJ sJ' piA ≤ levelRemoval L T γ M U K epsW s q mi qJ dJ sJ piA := by
  sorry

/-- **The level with removal falls as the judges' wrongful chance `q_J` rises** (`examples/sensitivity_bounds.py`,
part D: "U1 ... falls as qJ rises, and U0 ignores them"). For `q_J ≤ q_J'` in `[0, 1]`. -/
theorem levelRemoval_antitone_qJ {L T γ M U : ℝ} {K : ℕ} {epsW s q mi qJ qJ' dJ sJ piA : ℝ}
    (hL : 0 ≤ L) (hT : 0 < T) (hγ : 0 ≤ γ) (hM : 0 ≤ M) (hU : 0 < U)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hm0 : 0 ≤ mi) (hm1 : mi ≤ 1)
    (hd0 : 0 ≤ dJ) (hd1 : dJ ≤ 1) (hqJ0 : 0 ≤ qJ) (hqq : qJ ≤ qJ') (hqJ1 : qJ' ≤ 1) (ha0 : 0 ≤ piA)
    (hsJ1 : sJ ≤ 1) :
    levelRemoval L T γ M U K epsW s q mi qJ' dJ sJ piA ≤ levelRemoval L T γ M U K epsW s q mi qJ dJ sJ piA := by
  sorry

/-! ### B7-56 / C7-41: removal against the ledger, input by input, at the worked values -/

/-- **The switching value of the judges' wrongful chance,** `q_J* = (1/9999)^{1/12}`: the panel of twelve judges finding
only on twelve has wrongful chance `s_J + (1 − s_J) q_J^12`, at most the per-trial budget `ε_W/J̄ = 1/5000` with
`s_J = 1/10000` exactly when `q_J^12 ≤ 1/9999`. -/
def qJStar : ℝ := (1 / 9999 : ℝ) ^ ((12 : ℝ)⁻¹)

/-- **`q_J* = 0.464` (supplement Section S10, "Which inputs move a decision"; `examples/decisions.out`, `0.4642`).**
`0.4641 < q_J* < 0.4642`, and `q_J*^12 = 1/9999`. -/
theorem qJStar_bounds : 0.4641 < qJStar ∧ qJStar < 0.4642 ∧ qJStar ^ 12 = 1 / 9999 := by
  sorry

/-- **Removal against the ledger as the judges' wrongful chance moves (supplement Section S10, "Which inputs move a
decision"; `examples/decisions.py`, branch B1).** At the worked values (`s = 1/100`, `q = 6/100`, miss `1/10`,
`d_J = 9/10`, `s_J = 1/10000`, `π_A = 1`, `ε_W = 1/100`, panels of at most `12` judges, `T = 100`, `m_P = 5`, `M = 5`),
for every `q_J ∈ [0, 1]`: removal beats the ledger alone, `M ≤ T m_P κ`, exactly when `q_J ≤ q_J* ≈ 0.4642`. So
`0.464` is the one switching value on `[0, 1]`, inside the range `1/4 → 10/13` (odds times ten). -/
theorem removal_beats_iff_qJ (qJ : ℝ) (h0 : 0 ≤ qJ) (h1 : qJ ≤ 1) :
    (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) qJ (9 / 10) (1 / 10000) 1 ↔
      qJ ≤ qJStar := by
  sorry

/-- **The other inputs plants measure do not move the decision within a factor of ten (supplement Section S10, "Which
inputs move a decision"; `examples/decisions.out`, branch B1).** Holding the others at the worked values, removal beats
the ledger alone (`M ≤ T m_P κ`) at every `s ∈ [0, 10/109]`, every `q ∈ [0, 30/77]`, every miss chance in
`[0, 10/19]`, every `π_A ∈ [1/10, 1]` and every `s_J ∈ [1/99991, 10/10009]`; each interval contains the script's range
"a tenth to ten times the worked value on the odds scale" (a chance of `1` from `1/10`). -/
theorem removal_beats_other_inputs :
    (∀ s : ℝ, 0 ≤ s → s ≤ 10 / 109 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) s (6 / 100) (1 / 10) (1 / 4) (9 / 10) (1 / 10000) 1) ∧
    (∀ q : ℝ, 0 ≤ q → q ≤ 30 / 77 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) q (1 / 10) (1 / 4) (9 / 10) (1 / 10000) 1) ∧
    (∀ mi : ℝ, 0 ≤ mi → mi ≤ 10 / 19 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) mi (1 / 4) (9 / 10) (1 / 10000) 1) ∧
    (∀ piA : ℝ, 1 / 10 ≤ piA → piA ≤ 1 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) (1 / 4) (9 / 10) (1 / 10000) piA) ∧
    (∀ sJ : ℝ, 1 / 99991 ≤ sJ → sJ ≤ 10 / 10009 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) (1 / 4) (9 / 10) sJ 1) := by
  sorry

/-- **The judges' power `d_J` moves the decision within a factor of ten too (supplement Section S10, "Which inputs move
a decision"; `examples/decisions.out`, branch B1, `dJ` unchanged on `[0.4942, 1]`).** Holding the others at the worked
values (`q_J = 1/4`), removal beats the ledger alone for every `d_J ∈ [0.4943, 1]` and not for any `d_J ∈ [0, 0.4941]`;
in particular not at `d_J = 9/19`, the lower end of the range "a tenth of the worked odds" (`9/10` has odds `9`). -/
theorem removal_dJ_switch :
    (∀ dJ : ℝ, 0.4943 ≤ dJ → dJ ≤ 1 →
      (5 : ℝ) ≤ 100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) (1 / 4) dJ (1 / 10000) 1) ∧
    (∀ dJ : ℝ, 0 ≤ dJ → dJ ≤ 0.4941 →
      100 * 5 * kappaR 12 (1 / 100) (1 / 100) (6 / 100) (1 / 10) (1 / 4) dJ (1 / 10000) 1 < 5) ∧
    (9 / 19 : ℝ) ≤ 0.4941 := by
  sorry

end

end PartB

section PartC

open Veil

noncomputable section

/-! ## C1. The Neyman–Pearson step of the power minima (Section 7, "What can be certified") -/

/-- (definition) The binomial chance of `i` events in `n` independent draws at rate `x`. -/
def npPmf (n : ℕ) (x : ℝ) (i : ℕ) : ℝ := (n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i)

/-- (definition) The chance that a randomized test of the count, certifying with chance `φ i` on a count of `i`
events, certifies, when the `n` draws have rate `x`. -/
def npExp (n : ℕ) (x : ℝ) (φ : ℕ → ℝ) : ℝ := ∑ i ∈ Finset.range (n + 1), φ i * npPmf n x i

/-- (definition) The randomized tests of the count at level `δ` against the rate `x₀`: values in `[0, 1]`, and
chance at most `δ` of certifying when the rate is `x₀`. -/
def npLevelTests (n : ℕ) (x0 δ : ℝ) : Set (ℕ → ℝ) :=
  {φ | (∀ i, 0 ≤ φ i ∧ φ i ≤ 1) ∧ npExp n x0 φ ≤ δ}

/-- (definition) **The Neyman–Pearson power.** The largest chance, at the true rate `p`, with which a randomized
level-`δ` test of the count certifies that the rate is below `x₀` (the least upper bound over `npLevelTests`). -/
def npPower (n : ℕ) (x0 δ p : ℝ) : ℝ := sSup ((fun φ => npExp n p φ) '' npLevelTests n x0 δ)

/-- (definition) The threshold test: certify on fewer than `c` events, with chance `γ` on exactly `c`, never above. -/
def npThreshold (c : ℕ) (γ : ℝ) : ℕ → ℝ := fun i => if i < c then 1 else if i = c then γ else 0

/-- **The Neyman–Pearson lemma, finite form.** On a finite set of outcomes with chances `P₀` (the null) and `P₁`
(the alternative), let a test `φ*` certify fully wherever `P₁ > k·P₀` would be needed for it to stop (it is below `1`
only where `P₁ ≤ k·P₀`) and not at all where `P₁ < k·P₀` (it is positive only where `P₁ ≥ k·P₀`), for some
`k ≥ 0`. Then every test `φ` with values in `[0, 1]` whose chance under `P₀` is at most that of `φ*` has at most the
chance of `φ*` under `P₁`. -/
theorem np_lemma {Ω : Type*} (s : Finset Ω) (P0 P1 φ φs : Ω → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hφ : ∀ ω ∈ s, 0 ≤ φ ω ∧ φ ω ≤ 1)
    (hs1 : ∀ ω ∈ s, φs ω < 1 → P1 ω ≤ k * P0 ω) (hs0 : ∀ ω ∈ s, 0 < φs ω → k * P0 ω ≤ P1 ω)
    (hsize : ∑ ω ∈ s, φ ω * P0 ω ≤ ∑ ω ∈ s, φs ω * P0 ω) :
    ∑ ω ∈ s, φ ω * P1 ω ≤ ∑ ω ∈ s, φs ω * P1 ω := by
  sorry

/-- **The threshold test is most powerful (Neyman–Pearson for the binomial count).** Let `0 ≤ p ≤ x₀` and
`0 < x₀ < 1`, `c ≤ n` and any `γ`. Every randomized test of the count of `n` independent draws, with values in
`[0, 1]`, whose chance of certifying at the rate `x₀` is at most that of the threshold test `npThreshold c γ`, has
at most the threshold test's chance of certifying at the rate `p`. -/
theorem np_threshold_most_powerful (n c : ℕ) (hc : c ≤ n) (γ : ℝ)
    {p x0 : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x0) (hx0 : 0 < x0) (hx1 : x0 < 1) (φ : ℕ → ℝ)
    (hφ : ∀ i, 0 ≤ φ i ∧ φ i ≤ 1) (hsize : npExp n x0 φ ≤ npExp n x0 (npThreshold c γ)) :
    npExp n p φ ≤ npExp n p (npThreshold c γ) := by
  sorry

/-- **The randomized Neyman–Pearson test (Section 7, "What can be certified").** Let `0 ≤ p ≤ x₀`, `0 < x₀ < 1`
and `δ ∈ [0, 1]`. Some threshold test, certifying on fewer than `c ≤ n` events and with chance `γ ∈ [0, 1]` on `c`,
certifies with chance exactly `δ` at the rate `x₀`, and its chance at the rate `p` is the largest of every
randomized level-`δ` test of the count: it is `npPower n x₀ δ p`, and that largest value is attained. -/
theorem np_test (n : ℕ) {p x0 δ : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x0) (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∃ c ≤ n, ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ npExp n x0 (npThreshold c γ) = δ ∧
      IsGreatest ((fun φ => npExp n p φ) '' npLevelTests n x0 δ) (npExp n p (npThreshold c γ)) ∧
      npPower n x0 δ p = npExp n p (npThreshold c γ) := by
  sorry

/-- (definition) A test of the count of `n` draws read on `n + 1` draws by setting one draw aside at random: on `j`
events the set-aside draw is an event with chance `j/(n+1)`. -/
def npLift (n : ℕ) (φ : ℕ → ℝ) : ℕ → ℝ :=
  fun j => (j : ℝ) / (n + 1) * φ (j - 1) + ((n : ℝ) + 1 - j) / (n + 1) * φ j

/-- **The Neyman–Pearson power cannot fall as the count grows.** Let `0 ≤ p ≤ x₀`, `0 < x₀ < 1` and `δ ∈ [0, 1]`.
For `n ≤ n'`, the most power of a randomized level-`δ` test of the count of `n` draws is at most that of `n'` draws:
a test of `n` draws is one of `n'` draws that sets the others aside. -/
theorem npPower_mono {p x0 δ : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x0) (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {n n' : ℕ} (hn : n ≤ n') : npPower n x0 δ p ≤ npPower n' x0 δ p := by
  sorry

/-- **The exact test is a level-`δ` test, so its power is at most the Neyman–Pearson power.** With `testPower`
of `Veil.MeasuredIII` (certify below `x₀` when the exact one-sided binomial tail at the count is at most `δ`), for
`0 ≤ p ≤ x₀`, `0 < x₀ < 1` and `δ ∈ [0, 1]`: `testPower n x₀ δ p ≤ npPower n x₀ δ p`. -/
theorem testPower_le_npPower (n : ℕ) {p x0 δ : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x0) (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : Veil.MeasuredIII.testPower n x0 δ p ≤ npPower n x0 δ p := by
  sorry

/-- **The paper's step (Section 7, "What can be certified").** Below a count `n₀` at which the randomized
Neyman–Pearson test's power is under `β`, the exact test's power is under `β` at every count: with the paper's
`x₀ = 2/100` (or `15/1000`), `p = 1/100`, `δ = δ_s = 1/6000` and `β = 0.8`. -/
theorem np_below_stays_below {p x0 δ β : ℝ} (hp0 : 0 ≤ p) (hpx : p ≤ x0) (hx0 : 0 < x0) (hx1 : x0 < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (n0 : ℕ) (h : npPower n0 x0 δ p < β) :
    ∀ n ≤ n0, npPower n x0 δ p < β ∧ Veil.MeasuredIII.testPower n x0 δ p < β := by
  sorry

/-! ## C2. The table of two rules on one menu (the catalog's Section 3.4) -/

/-- (definition) The rows of the table of the catalog's Section 3.4, as (repeat charge, other charges, service, review),
the charges per million, the service in useful completions per 100 arrivals and the review in reviewer-minutes per 100
arrivals: `0` the simpler configuration, `1` narrower permissions, `2` the stake-backed re-entry restriction,
`3` both measures. -/
def menuRow : Fin 4 → ℕ × ℕ × ℕ × ℕ
  | 0 => (80, 60, 96, 60)
  | 1 => (40, 58, 95, 80)
  | 2 => (32, 60, 92, 90)
  | 3 => (28, 75, 90, 99)

/-- (definition) A row's total bound: its repeat charge plus its other charges. -/
def menuTotal (i : Fin 4) : ℕ := (menuRow i).1 + (menuRow i).2.1

/-- (definition) A row meets all three requirements: total bound within the tolerance `100`, service at least the
level `90`, review within the budget `100`. -/
def menuMeets (i : Fin 4) : Bool :=
  decide (menuTotal i ≤ 100) && decide (90 ≤ (menuRow i).2.2.1) && decide ((menuRow i).2.2.2 ≤ 100)

/-- **The catalog's Section 3.4, the table and the two rules (`examples/menu_choice.py`).** The totals are `140, 98, 92,
103`; narrower permissions and the stake-backed restriction meet all three requirements and the other two rows exceed
the tolerance; all four are within the review budget. The least-hazard rule takes the stake-backed restriction: its
bound `92` is the least of the four, strictly, and it meets the service level. The tolerance-then-service rule takes
narrower permissions: among the rows within the tolerance it alone has the most service, `95`, at a bound of `98`.
Both measures together have the smallest repeat charge, `28`, and exceed the tolerance, though each measure alone
is within it. -/
theorem worked_menu_table :
    (menuTotal 0 = 140 ∧ menuTotal 1 = 98 ∧ menuTotal 2 = 92 ∧ menuTotal 3 = 103) ∧
      (∀ i, menuMeets i = true ↔ i = 1 ∨ i = 2) ∧
      (∀ i, (menuRow i).2.2.2 ≤ 100) ∧
      (∀ i, i ≠ 2 → menuTotal 2 < menuTotal i) ∧ 90 ≤ (menuRow 2).2.2.1 ∧
      (∀ i, menuTotal i ≤ 100 → i ≠ 1 → (menuRow i).2.2.1 < (menuRow 1).2.2.1) ∧ menuTotal 1 ≤ 100 ∧
      (menuRow 1).2.2.1 = 95 ∧
      (∀ i, i ≠ 3 → (menuRow 3).1 < (menuRow i).1) ∧ 100 < menuTotal 3 ∧ menuTotal 1 ≤ 100 ∧
      menuTotal 2 ≤ 100 := by
  sorry

/-! ## C3. Proposition S7.1 at a zero floor, and unbounded demand (Proposition S7.1) -/

section Tiers

open Veil.Tiers

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition S7.1 at a zero floor.** Under the premises of `Veil.Tiers.three_tiers`, let the floor be `φ = 0`.
Then there are a hazard price `λ > 0`, `t₂ = α/λ` and the `m`-th largest exposure `v` such that the three tiers hold
as in `three_tiers`, and, when the common level `ℓ = max φ v` is positive, the floor satisfies
`ϖ + α·n_F ≤ λ·U_F`, with `n_F` and `U_F` the number and the sum of `u p` of the floor-tier parties (`u p > t₂`) whose
demand exceeds `φ`. -/
theorem three_tiers_zero_floor (m : ℕ) (c a ϖ α φ : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ < 1)
    (hα : α = (1 - ϖ) / Fintype.card ι)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hφ : IsGreatest {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} φ)
    (hopt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
      ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p)
    (hφz : φ = 0) :
    ∃ lam t₂ v : ℝ, 0 < lam ∧ t₂ = α / lam ∧ IsMth m e v ∧
      (∀ p, t₂ < u p → e p = min (D p) φ) ∧
      (∀ p, t₂ - c < u p → u p < t₂ → e p = min (D p) (max φ v)) ∧
      (∀ p, u p < t₂ - c → e p = D p) ∧
      (0 < max φ v →
        ϖ + α * ((Finset.univ.filter (fun p => t₂ < u p ∧ φ < D p)).card : ℝ) ≤
          lam * ∑ p ∈ Finset.univ.filter (fun p => t₂ < u p ∧ φ < D p), u p) := by
  sorry

/-- **A demand above `a/c` is never reached (Proposition S7.1, "unbounded demand").** With `c > 0`, every
`u p ≥ 0` and `0 < m ≤ n`, every exposure `e ≥ 0` within the allotment `a` has `e p ≤ a/c` for every party: a single
party's exposure is among the adversary's `m` largest. So a demand above `a/c` never binds; it acts as an unbounded
demand. -/
theorem exposure_le_allot (m : ℕ) (c a : ℝ) (u e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m)
    (hm : m ≤ Fintype.card ι) (he0 : ∀ p, 0 ≤ e p) (he : hazard m c u e ≤ a) (p : ι) : e p ≤ a / c := by
  sorry

/-- **With unbounded demand the program of Proposition S7.1 is that of Proposition 10.2.** Let `c > 0`, every
`u p ≥ 0`, `0 < m ≤ n`, and every demand above `a/c`. For a feasible `e` (`e ≥ 0`, within the allotment): (1) its
floor of Proposition S7.1 (the largest `ψ` with `min (D p) ψ ≤ e p` for every `p`) is its least exposure; and
(2) `e` maximizes `ϖ·ψ + α·Σ_p e' p` over every feasible `e'` with demand `D` and every level `ψ` of `e'` exactly when
it maximizes it over every `e' ≥ 0` within the allotment and every `ψ ≤ min_p e' p`, the program of
Proposition 10.2 (where demand does not bind). -/
theorem unbounded_demand_same_program (m : ℕ) (c a ϖ α φ : ℝ) (u D e : ι → ℝ) (hc : 0 < c)
    (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hbig : ∀ p, a / c < D p)
    (he0 : ∀ p, 0 ≤ e p) (he : hazard m c u e ≤ a) :
    (((∀ p, φ ≤ e p) ∧ ∃ p, e p = φ) ↔ IsGreatest {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} φ) ∧
      ((∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → hazard m c u e' ≤ a →
          ∀ ψ : ℝ, (∀ p, ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p) ↔
        (∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
          ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p)) := by
  sorry

/-- **With unbounded demand the full tier is empty (Proposition S7.1).** Under the premises of
`Veil.Tiers.three_tiers`, with every demand above `a/c` in place of the binding allotment and nonnegative demands:
there are a hazard price `λ > 0`, `t₂ = α/λ` and the `m`-th largest exposure `v` such that no party has
`u p < t₂ − c` (the full tier is empty), every party with `u p > t₂` is served the floor `φ`, which is the least
exposure, and every party with `t₂ − c < u p < t₂` is served the common level `max φ v`. With
`unbounded_demand_same_program` this is the allocation of Proposition 10.2's program. -/
theorem unbounded_demand_no_full_tier (m : ℕ) (c a ϖ α φ : ℝ) (u D e : ι → ℝ) (hc : 0 < c)
    (hu : ∀ p, 0 ≤ u p) (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ < 1)
    (hα : α = (1 - ϖ) / Fintype.card ι) (hbig : ∀ p, a / c < D p)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : hazard m c u e ≤ a)
    (hφ : IsGreatest {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} φ)
    (hopt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → hazard m c u e' ≤ a →
      ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p) :
    (∀ p, φ ≤ e p) ∧ (∃ p, e p = φ) ∧
      ∃ lam t₂ v : ℝ, 0 < lam ∧ t₂ = α / lam ∧ IsMth m e v ∧
        (∀ p, t₂ - c ≤ u p) ∧ (∀ p, t₂ < u p → e p = φ) ∧
        (∀ p, t₂ - c < u p → u p < t₂ → e p = max φ v) := by
  sorry

end Tiers

end

end PartC

section PartD

open Veil

noncomputable section

/-! ## Proposition S10.1 in a finite model: the union over positions and the product of verdicts derived -/

section ForesightFinite

variable {ι Ω K : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype K] [DecidableEq K]

/-- **Proposition S10.1, one round, in a finite model.** Given what the controller has observed, the round's outcome `ω`
has weights `P` summing to one. Its state and whatever the adversary knows form `kn ω` (any finite type): whether the
round is blind, whether the certificates hold, the set `A` of the adversary's positions (at most `m` where the
certificates hold), and its attempts `att`, any function of what it knows. Each position `p` has `k` verdicts
`verd ω p`; an attempt escapes when all `k` pass, and an escape harms (`hit`) with chance at most `γ·e p` given the
state and the escape. Where the certificates hold in a round that is not blind, the authorizers' verdicts on `p` are
independent given the state and what the adversary knows, the `i`-th passing with chance `pv κ p i ∈ [0, ρ_A]`
(`hind`: the law of the verdict vector given `κ` is the product law). The round is blind while the certificates hold
with chance at most `s̄`, and the parties' own term (`own`) harms while they hold with chance at most `Σ_p u p·e p`.
Then the chance that the certificates hold and a harm passes through the bottleneck, by an adversarial position or by
the parties' own term, is at most `γ·ῑ·Top_m(e) + Σ_p u p·e p` with `ῑ = s̄ + (1 − s̄)·ρ_A^k`. The union over the
positions and the product of the verdicts are derived here, not assumed. -/
theorem foresight_round_finite (m k : ℕ) (γ ρ sbar : ℝ) (P : Ω → ℝ) (kn : Ω → K) (blind cert : K → Bool)
    (A : K → Finset ι) (att : K → ι → Bool) (pv : K → ι → Fin k → ℝ) (verd : Ω → ι → Fin k → Bool)
    (hit : Ω → ι → Bool) (own : Ω → Bool) (u e : ι → ℝ)
    (hm_le : m ≤ Fintype.card ι) (hP0 : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (hs : ∑ ω, P ω * (if blind (kn ω) = true ∧ cert (kn ω) = true then 1 else 0) ≤ sbar)
    (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (he : ∀ p, 0 ≤ e p)
    (hA : ∀ κ, cert κ = true → (A κ).card ≤ m)
    (hpv0 : ∀ κ p i, 0 ≤ pv κ p i) (hpv : ∀ κ p i, cert κ = true → blind κ = false → pv κ p i ≤ ρ)
    (hind : ∀ κ p (w : Fin k → Bool), cert κ = true → blind κ = false →
      ∑ ω, P ω * (if kn ω = κ ∧ verd ω p = w then 1 else 0) =
        (∑ ω, P ω * (if kn ω = κ then 1 else 0)) * ∏ i, (if w i = true then pv κ p i else 1 - pv κ p i))
    (hhit : ∀ κ p, cert κ = true →
      ∑ ω, P ω * (if kn ω = κ ∧ (∀ i, verd ω p i = true) ∧ hit ω p = true then 1 else 0) ≤
        γ * e p * ∑ ω, P ω * (if kn ω = κ ∧ (∀ i, verd ω p i = true) then 1 else 0))
    (hown : ∑ ω, P ω * (if cert (kn ω) = true ∧ own ω = true then 1 else 0) ≤ ∑ p, u p * e p) :
    ∑ ω, P ω * (if cert (kn ω) = true ∧ ((∃ p ∈ A (kn ω), att (kn ω) p = true ∧ (∀ i, verd ω p i = true) ∧
        hit ω p = true) ∨ own ω = true) then 1 else 0) ≤
      hazard m (γ * (sbar + (1 - sbar) * ρ ^ k)) u e := by
  sorry

end ForesightFinite

section ForesightOverTime

variable {α β ι K : Type} [Fintype α] [DecidableEq β] [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]

/-- The joint weight, over the round that follows the first `t` rounds, of a quantity `F h x` of that round (`h` the
world history of the `t` rounds, newest first, `x` the round's outcome), together with the first `t` rounds being seen
by the bottleneck as `o`. Divided by `obsMass P obs t o`, it is the mean of `F` given the observed history `o`. -/
def obsRound (P : Process α) (obs : α → β) (t : ℕ) (o : List β) (F : List α → α → ℝ) : ℝ :=
  ∑ f : Fin t → α, ∑ x, if (List.ofFn f).map obs = o then
    Veil.Measured.mass P (List.ofFn f) * P.law (List.ofFn f) x * F (List.ofFn f) x else 0

/-- **Proposition S10.1 over time, in a finite model, with Corollary 5.2's second form.** The world is a process on a
finite alphabet; the bottleneck sees the image of each outcome under `obs`. In the round after a world history `h`,
`kn h x` is the round's state and whatever the adversary knows (any finite type), and the premises of
`foresight_round_finite` hold given each observed history `o` of every length `t` (written with `obsRound`, the joint
weight with `o`): blind while the certificates hold with chance at most `s̄`; the verdicts independent given the state
and what the adversary knows, each passing with chance at most `ρ_A` where the certificates hold and the round is not
blind; an escape harming with chance at most `γ·e_o(p)`; the parties' own term at most `Σ_p u_o(p)·e_o(p)`; at most `m`
adversarial positions where the certificates hold. A harm in a round after a history in `G` (the certificates hold)
is an escape that harms or the parties' own harm, with the certificates holding in that round. If the allotment `a o`
covers `γ·ῑ·Top_m(e_o) + Σ_p u_o(p)·e_o(p)`, `ῑ = s̄ + (1 − s̄)·ρ_A^k`, and is within what remains of `L₀` along every
reachable history, then the chance of a harm within `T` rounds is at most the chance that the certificates fail within
them plus `L₀`, whatever the adversary knows. -/
theorem foresight_ledger_finite (P : Process α) (obs : α → β) (harm : List α → α → Bool) (G : List α → Bool)
    (L₀ : ℝ) (a : List β → ℝ) (m k : ℕ) (γ ρ sbar : ℝ) (u e : List β → ι → ℝ) (kn : List α → α → K)
    (blind cert : K → Bool) (A : K → Finset ι) (att : K → ι → Bool) (pv : K → ι → Fin k → ℝ)
    (verd : List α → α → ι → Fin k → Bool) (hit : List α → α → ι → Bool) (own : List α → α → Bool)
    (hm_le : m ≤ Fintype.card ι) (hγ : 0 ≤ γ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (he : ∀ o p, 0 ≤ e o p)
    (hA : ∀ κ, cert κ = true → (A κ).card ≤ m)
    (hpv0 : ∀ κ p i, 0 ≤ pv κ p i) (hpv : ∀ κ p i, cert κ = true → blind κ = false → pv κ p i ≤ ρ)
    (hs : ∀ t o, obsRound P obs t o (fun h x => if blind (kn h x) = true ∧ cert (kn h x) = true then 1 else 0) ≤
      sbar * Veil.Measured.obsMass P obs t o)
    (hind : ∀ t o κ p (w : Fin k → Bool), cert κ = true → blind κ = false →
      obsRound P obs t o (fun h x => if kn h x = κ ∧ verd h x p = w then 1 else 0) =
        obsRound P obs t o (fun h x => if kn h x = κ then 1 else 0) *
          ∏ i, (if w i = true then pv κ p i else 1 - pv κ p i))
    (hhit : ∀ t o κ p, cert κ = true →
      obsRound P obs t o (fun h x => if kn h x = κ ∧ (∀ i, verd h x p i = true) ∧ hit h x p = true then 1 else 0) ≤
        γ * e o p * obsRound P obs t o (fun h x => if kn h x = κ ∧ (∀ i, verd h x p i = true) then 1 else 0))
    (hown : ∀ t o, obsRound P obs t o (fun h x => if cert (kn h x) = true ∧ own h x = true then 1 else 0) ≤
      (∑ p, u o p * e o p) * Veil.Measured.obsMass P obs t o)
    (hharm : ∀ h x, G h = true → harm h x = true → cert (kn h x) = true ∧
      ((∃ p ∈ A (kn h x), att (kn h x) p = true ∧ (∀ i, verd h x p i = true) ∧ hit h x p = true) ∨ own h x = true))
    (hcap : ∀ o, hazard m (γ * (sbar + (1 - sbar) * ρ ^ k)) (u o) (e o) ≤ a o)
    (hspend : ∀ h, Reach P h → a (h.map obs) ≤ remaining L₀ (fun h' => a (h'.map obs)) h)
    (hG : G [] = true) (T : ℕ) :
    harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  sorry

end ForesightOverTime

/-! ## Proposition S10.2 in a finite model: the per-attempt premises and the linearity step derived -/

section RemovalFinite

variable {α β S : Type} [Fintype α] [DecidableEq β] [Fintype S] [DecidableEq S]

/-- **Proposition S10.2 in a finite model (removal without the premise).** The world is a process on a finite alphabet,
seen by the controller through `obs`. The round after the history `h` with outcome `x` has the state `st h x`, which the
adversary knows (blind or not by `blindS`); each of the units `j` attempts (`att h σ j`) as any function of the past and
the state, at most `m_P` of them in any state; a unit harms (`hit`) only if it attempts, and is removed (`rem`). Given
each observed history the round is blind with chance at most `s̄`. Given the past and the state: in a blind round an
attempt harms with chance at most `γ·θ`; in a round that is not blind an attempt harms with chance at most `η'` and ends
in removal with chance at least `κ' > 0`. The removals along every reachable history are at most `M` (each forfeits a
deposit). If every harm is some unit's harm, then these units harm within `T` rounds with chance at most
`T·m_P·s̄·γθ + M·η'/κ'`. The aggregate premise of `Veil.Records.removal_without_premise`
(`κ'·E[harms] ≤ η'·E[removals]` in the rounds that are not blind) is derived here from the per-attempt premises. -/
theorem removal_finite {n : ℕ} (P : Process α) (obs : α → β) (st : List α → α → S) (blindS : S → Bool)
    (att : List α → S → Fin n → Bool) (hit rem : List α → α → Fin n → Bool) (harm : List α → α → Bool)
    (mP : ℕ) (γ θ sbar η κ M : ℝ) (T : ℕ)
    (hγ : 0 ≤ γ) (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hκ : 0 < κ)
    (hs : ∀ t o, obsRound P obs t o (fun h x => if blindS (st h x) = true then 1 else 0) ≤
      sbar * Veil.Measured.obsMass P obs t o)
    (hatt : ∀ h σ, Reach P h → (Finset.univ.filter fun j => att h σ j = true).card ≤ mP)
    (hhit : ∀ h x j, hit h x j = true → att h (st h x) j = true)
    (hblind : ∀ h σ j, Reach P h → blindS σ = true → att h σ j = true →
      ∑ x, P.law h x * (if st h x = σ ∧ hit h x j = true then 1 else 0) ≤
        γ * θ * ∑ x, P.law h x * (if st h x = σ then 1 else 0))
    (hharmη : ∀ h σ j, Reach P h → blindS σ = false → att h σ j = true →
      ∑ x, P.law h x * (if st h x = σ ∧ hit h x j = true then 1 else 0) ≤
        η * ∑ x, P.law h x * (if st h x = σ then 1 else 0))
    (hremκ : ∀ h σ j, Reach P h → blindS σ = false → att h σ j = true →
      κ * ∑ x, P.law h x * (if st h x = σ then 1 else 0) ≤
        ∑ x, P.law h x * (if st h x = σ ∧ rem h x j = true then 1 else 0))
    (hM : ∀ h, Reach P h →
      catchesAlong (fun h x => (((Finset.univ.filter fun j => rem h x j = true).card : ℕ) : ℝ)) h ≤ M)
    (hharm : ∀ h x, harm h x = true → ∃ j, hit h x j = true) :
    firstHarm P.law harm T [] ≤ T * mP * sbar * γ * θ + η / κ * M := by
  sorry

end RemovalFinite

end

end PartD

section PartE

open scoped ENNReal

open Veil

noncomputable section

/-! ## E1. The race with a ratio that rises, summed over the chains (Section 10, "The guarantee", last paragraph) -/

section RaceSum

variable {α : Type} [Fintype α]

/-- (definition) A chain is live after history `h` while none of the steps along `h` ended in its catch (its
deposit's forfeit). -/
def chainLive (caught : List α → α → Bool) : List α → Bool
  | [] => true
  | x :: h => chainLive caught h && !caught h x

/-- (definition) A chain's harms in the stopped process: an attempt after `h` counts only while the certificates
have held through `h`. -/
def stopHarm (G : List α → Bool) (harm : List α → α → Bool) : List α → α → Bool :=
  fun h x => harm h x && G h

/-- (definition) A chain ends in the stopped process at its catch, or when the process stops (the certificates have
failed). -/
def stopCaught (G : List α → Bool) (caught : List α → α → Bool) : List α → α → Bool :=
  fun h x => caught h x || !G h

/-- (definition) The ratio at which a chain ends along a path: `chainEnd harm caught r xs h` reads the outcomes `xs`
(oldest first) after the history `h`, and is the ratio `r` known at the attempt that ends the chain in a harm or a
catch, or the ratio after the last outcome if neither comes. -/
def chainEnd (harm caught : List α → α → Bool) (r : List α → ℝ) : List α → List α → ℝ
  | [], h => r h
  | x :: xs, h => if harm h x then r h else if caught h x then r h else chainEnd harm caught r xs (x :: h)

/-- **The race with a ratio that rises, summed over the chains, in expectation (Section 10, "The guarantee", the last
paragraph).** A process `P` with outcomes in a finite set; the bottleneck sees each outcome through `obs`; `G h` says
that the certificates have held through `h` (it holds at the start and, once false, stays false: `hGmono`). Every harm
in a round entered with the certificates held is a harm `harmO` that the ledger covers, or the attempt of a chain
`c ∈ C` (the identities one deposit backs in turn) not yet caught (`hsplit`). At every reachable history where the
certificates hold, chain `c`'s next attempt harms with chance `H` and is caught without a harm with chance `C'` where
`H ≤ r_c·(H + C')`, with `r_c ≥ 0` the ratio known then (`hratio`; with `r_c` the largest ratio certified so far it
rises along a path). The ledger covers the joint event at the bottleneck's histories with the allotments `a`
(`hcover`, Corollary 5.2's second form). Then the chance of a harm within `T` rounds is at most the chance that the
certificates fail within `T` plus the mean, over the paths of `T` rounds, of the allotments of the rounds before `T`
plus, summed over the chains, the ratio at which each chain ends in the process stopped when the certificates fail
(its harm, its catch, the stop, or `T`). -/
theorem race_chains_expect {β ι : Type} [DecidableEq β] (P : Process α) (obs : α → β) (G : List α → Bool)
    (harm harmO : List α → α → Bool) (C : Finset ι) (harmc caught : ι → List α → α → Bool) (r : ι → List α → ℝ)
    (a : List β → ℝ) (T : ℕ)
    (hG : G [] = true) (hGmono : ∀ h x, G (x :: h) = true → G h = true)
    (hsplit : ∀ h x, G h = true → harm h x = true →
      harmO h x = true ∨ ∃ c ∈ C, harmc c h x = true ∧ chainLive (caught c) h = true)
    (hr0 : ∀ c h, 0 ≤ r c h)
    (hratio : ∀ c ∈ C, ∀ h, Reach P h → G h = true →
      raceHarmNext P.law (harmc c) h ≤
        r c h * (raceHarmNext P.law (harmc c) h + raceCatchNext P.law (harmc c) (caught c) h))
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harmO G t o ≤ a o * Measured.obsMass P obs t o) :
    harmWithin P harm T [] ≤ failWithin P G T [] +
      Measured.extMean P T [] (fun h => ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs) +
        ∑ c ∈ C, chainEnd (stopHarm G (harmc c)) (stopCaught G (caught c)) (r c) h.reverse []) := by
  sorry

/-- **The race with a ratio that rises, summed over the chains (Section 10, "The guarantee", the last paragraph):
`Pr(severe harm by T) ≤ Pr(G fails) + L₀`.** With the premises of `race_chains_expect`, let `D h` be the lives the
ledger debits along a path `h` of `T` rounds when step 3 debits each rise for the lives still able to harm, so that on
every reachable path the lives debited are at least the sum over the chains of the ratios at which they end
(`hlives`), and let the allotments of the rounds before `T` and the lives debited sum to at most `L₀` on every
reachable path (`hledger`: the ledger debits at most `L₀`). Then the chance of a harm within `T` rounds is at most the
chance that the certificates fail within `T` plus `L₀`. -/
theorem race_chains_guarantee {β ι : Type} [DecidableEq β] (P : Process α) (obs : α → β) (G : List α → Bool)
    (harm harmO : List α → α → Bool) (C : Finset ι) (harmc caught : ι → List α → α → Bool) (r : ι → List α → ℝ)
    (a : List β → ℝ) (D : List α → ℝ) (L₀ : ℝ) (T : ℕ)
    (hG : G [] = true) (hGmono : ∀ h x, G (x :: h) = true → G h = true)
    (hsplit : ∀ h x, G h = true → harm h x = true →
      harmO h x = true ∨ ∃ c ∈ C, harmc c h x = true ∧ chainLive (caught c) h = true)
    (hr0 : ∀ c h, 0 ≤ r c h)
    (hratio : ∀ c ∈ C, ∀ h, Reach P h → G h = true →
      raceHarmNext P.law (harmc c) h ≤
        r c h * (raceHarmNext P.law (harmc c) h + raceCatchNext P.law (harmc c) (caught c) h))
    (hcover : ∀ (t : ℕ) (o : List β), Measured.jointHarm P obs harmO G t o ≤ a o * Measured.obsMass P obs t o)
    (hlives : ∀ h, Reach P h → h.length = T →
      ∑ c ∈ C, chainEnd (stopHarm G (harmc c)) (stopCaught G (caught c)) (r c) h.reverse [] ≤ D h)
    (hledger : ∀ h, Reach P h → h.length = T → ∑ s ∈ Finset.range T, a ((h.drop (T - s)).map obs) + D h ≤ L₀) :
    harmWithin P harm T [] ≤ failWithin P G T [] + L₀ := by
  sorry

end RaceSum

/-! ## E2. The confidence level exists on all of `[0, 1]` (Section 10, "The confidence level") -/

section Level

/-- (definition) Round `t`'s least hazard at the level `δ`: the least of `H_λ` over the round's plans `K t`, with the
upper ends `u t δ`. -/
def leastAtLevel {Λ U : Type} (K : ℕ → Set Λ) (Hl : ℕ → Λ × U → ℝ) (u : ℕ → ℝ → U) (t : ℕ) (δ : ℝ) : ℝ :=
  sInf ((fun p => Hl t (p, u t δ)) '' K t)

/-- **Each round's least hazard is continuous in the level, and attained.** If round `t`'s plans form a fixed nonempty
compact set `K t`, `H_λ` is continuous in the plan and the upper ends jointly on `K t` (`ContinuousOn` on
`K t ×ˢ univ`), and the upper ends `u t` are continuous in the level on `[0, 1]`, then the least hazard
`leastAtLevel` is continuous on `[0, 1]`, and at every level some plan of `K t` attains it. -/
theorem leastAtLevel_continuousOn {Λ U : Type} [TopologicalSpace Λ] [TopologicalSpace U] (K : ℕ → Set Λ)
    (hK : ∀ t, IsCompact (K t)) (hKne : ∀ t, (K t).Nonempty) (Hl : ℕ → Λ × U → ℝ)
    (hH : ∀ t, ContinuousOn (Hl t) (K t ×ˢ Set.univ)) (u : ℕ → ℝ → U)
    (hu : ∀ t, ContinuousOn (u t) (Set.Icc 0 1)) (t : ℕ) :
    ContinuousOn (leastAtLevel K Hl u t) (Set.Icc 0 1) ∧
      ∀ δ, ∃ p ∈ K t, Hl t (p, u t δ) = leastAtLevel K Hl u t δ := by
  sorry

/-- **The confidence level exists on all of `[0, 1]` (Section 10, "The confidence level"), from the paper's premises.**
With each round's plans a fixed nonempty compact set on which `H_λ` is continuous in the plan and the upper ends, and
the upper ends continuous in the level, the level's part of the certified bound,
`E(δ) = Σ_t (H*_t(δ) − H*_t(1))⁺ + δ` in `[0, ∞]` with `H*_t = leastAtLevel`, has a least point on `[0, 1]`, and its
value there is at most `E(1) = 1`. That the upper ends are nonincreasing in the level and trivial at `0` is not
used. -/
theorem level_exists_compact {Λ U : Type} [TopologicalSpace Λ] [TopologicalSpace U] (K : ℕ → Set Λ)
    (hK : ∀ t, IsCompact (K t)) (hKne : ∀ t, (K t).Nonempty) (Hl : ℕ → Λ × U → ℝ)
    (hH : ∀ t, ContinuousOn (Hl t) (K t ×ˢ Set.univ)) (u : ℕ → ℝ → U)
    (hu : ∀ t, ContinuousOn (u t) (Set.Icc 0 1)) :
    ∃ δ ∈ Set.Icc (0 : ℝ) 1, (∀ δ' ∈ Set.Icc (0 : ℝ) 1,
      (∑' t, ENNReal.ofReal (leastAtLevel K Hl u t δ - leastAtLevel K Hl u t 1)) + ENNReal.ofReal δ ≤
        (∑' t, ENNReal.ofReal (leastAtLevel K Hl u t δ' - leastAtLevel K Hl u t 1)) + ENNReal.ofReal δ') ∧
      (∑' t, ENNReal.ofReal (leastAtLevel K Hl u t δ - leastAtLevel K Hl u t 1)) + ENNReal.ofReal δ ≤ 1 := by
  sorry

end Level

end

end PartE

end Veil.Leftovers
