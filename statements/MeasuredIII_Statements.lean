/-
veil: statistics of certification, third part (Section 7's held batch and its numbers, the log-squared charge,
the power minima of Section 7 and of the supplement's Section S5, the burden and foresight numbers of Section 7,
Proposition S5.3's premise from an independent draw, Ville's inequality for Proposition 10.17(2), the probability
integral transform of Proposition S5.6(3), and Proposition 10.2's hazard as a sum over levels). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/MeasuredIII.lean` repeats every definition and statement word for
word. Its helper lemmas are not stated here.
A maximum over the held state's level (`holdMax`, the `G_P` of Section 7) is pinned on a grid: on each cell the pass
factor at the cell's right end times the keep factor at its left end bounds the function, checked in exact rationals by
`decide +kernel` (`examples/hold_grid.py` makes the grids). The exact test's power (`testPower`) is computed in natural
numbers at every count below a cut-off (`examples/power_scan.py` gives the data checked), with the binomial terms
rounded down and up in units of `b^n/2^700` so that the numbers stay short, and past the cut-off by Chernoff bounds.
Ville's inequality is proved along the tree of records of independent draws for every finite horizon, and passed to
the limit under `MeasureTheory.Measure.infinitePi`; mathlib's `MeasureTheory.maximal_ineq` is Doob's inequality for
nonnegative submartingales, and no maximal inequality for supermartingales is in mathlib v4.36.0.
Reused here: `Veil.Levers.held_escape_le` (the hold bound's premise), `Veil.MeasuredII.worked_g_eq` (the robust burden),
`Veil.Worked.antitone_le_iff`, `Veil.Tiers` (the example of three tiers), and `Veil.topSum` with `Veil.hazard` (the sum
over levels).
-/
import Veil.MeasuredII
import Veil.Levers
import Veil.Tiers
import Veil.Worked
import Veil.Findings

open scoped BigOperators

namespace Veil.MeasuredIII

open Veil

noncomputable section

set_option maxRecDepth 100000

/-! ## Proposition 7.10's worked example: the largest value `G_P` of `g_P` over `[θ₀, 1]`

The inputs of Section 7: adversarial seat share `q̄ = 6/100`, honest seats passing attempts with chance `θ₀ = 1/10`
outside blind rounds, so `ρ₀ = q̄ + (1 − q̄)·θ₀ = 77/500`. The largest value of a polynomial over `[1/10, 1]` is
pinned from below by its value at one rational point and from above by a grid: on a cell `[x, y]` the factor
`(q̄ + (1 − q̄)θ)^k` is at most its value at `y` and the factor that the plants leave is at most its value at `x`, and the
product of these two values is compared with the bound in exact rational arithmetic, checked by the kernel
(`decide +kernel`; no `native_decide`). -/

/-- (definition) Proposition 7.10(b)'s `g_P(θ) = (q̄ + (1 − q̄)θ)^k (1 − ((1 − q̄)θ)^{k_P})^P` at `q̄ = 6/100`: the chance that
an attempt in a held batch passes all `k` of its authorizers and none of the batch's `P` plants passes its panel of
`k_P` seats, in a state in which honest seats pass a plant and an attempt with chance `θ`. -/
def gHold (k kP P : ℕ) (θ : ℝ) : ℝ :=
  (6 / 100 + (1 - 6 / 100) * θ) ^ k * (1 - ((1 - 6 / 100) * θ) ^ kP) ^ P

/-- (definition) The same chance when a halted request is drawn again within the same state, up to `j` draws
(Section 7, "The round matters"): `(q̄ + (1 − q̄)θ)^k (1 − h^j)` with `h = 1 − (1 − ((1 − q̄)θ)^{k_P})^P` the chance that
the batch halts. At `j = 1` it is `g_P` (`gRedraw_one`). -/
def gRedraw (k kP P j : ℕ) (θ : ℝ) : ℝ :=
  (6 / 100 + (1 - 6 / 100) * θ) ^ k * (1 - (1 - (1 - ((1 - 6 / 100) * θ) ^ kP) ^ P) ^ j)

/-- (definition) `G^{(j)}`, the largest value of `gRedraw k kP P j` over `θ ∈ [θ₀, 1] = [1/10, 1]`; at `j = 1` it is
Proposition 7.10's `G_P` (it is attained: `holdMax_isGreatest`). -/
def holdMax (k kP P j : ℕ) : ℝ := sSup (gRedraw k kP P j '' Set.Icc (1 / 10) 1)

/-- **`G^{(1)} = G_P`.** One draw of the request is Proposition 7.10's `g_P`. -/
theorem gRedraw_one (k kP P : ℕ) (θ : ℝ) : gRedraw k kP P 1 θ = gHold k kP P θ := by
  sorry

/-- **`G^{(j)}` is attained.** The largest value of `gRedraw k kP P j` over `[1/10, 1]` exists and is `holdMax`. -/
theorem holdMax_isGreatest (k kP P j : ℕ) :
    IsGreatest (gRedraw k kP P j '' Set.Icc (1 / 10) 1) (holdMax k kP P j) := by
  sorry

/-- **`G_P` is a bound of Proposition 7.10(b)'s kind.** `holdMax k kP P 1` bounds `g_P` on `[θ₀, 1]`, the premise `hG` of
`Veil.Levers.held_escape_le` with `q̄ = 6/100` and `θ₀ = 1/10`. -/
theorem holdMax_bounds_gHold (k kP P : ℕ) :
    ∀ x : ℝ, 1 / 10 ≤ x → x ≤ 1 →
      (6 / 100 + (1 - 6 / 100) * x) ^ k * (1 - ((1 - 6 / 100) * x) ^ kP) ^ P ≤ holdMax k kP P 1 := by
  sorry

/-- **`G^{(j)}` rises with `j`.** A request drawn again more times within a state escapes no less often. -/
theorem holdMax_mono_redraw (k kP P : ℕ) {j j' : ℕ} (hj : j ≤ j') : holdMax k kP P j ≤ holdMax k kP P j' := by
  sorry

/-- **Proposition 7.10's worked example: `G_P` (Section 7, `examples/hold.py`).** Three plants a batch on panels of two
seats, `q̄ = 6/100`, `θ₀ = 1/10`: `G_P = 0.133` at two authorizers and `0.077` at three, and at both every `θ` at which
`g_P` attains `G_P` lies between a half and three fifths (the worst rounds are those in which honest seats pass between
a half and three fifths of what they see). -/
theorem worked_hold_GP :
    |holdMax 2 2 3 1 - 133 / 1000| ≤ 5 / 10000 ∧ |holdMax 3 2 3 1 - 77 / 1000| ≤ 5 / 10000 ∧
      (∀ θ : ℝ, 1 / 10 ≤ θ → θ ≤ 1 → gHold 2 2 3 θ = holdMax 2 2 3 1 → 1 / 2 ≤ θ ∧ θ ≤ 3 / 5) ∧
      (∀ θ : ℝ, 1 / 10 ≤ θ → θ ≤ 1 → gHold 3 2 3 θ = holdMax 3 2 3 1 → 1 / 2 ≤ θ ∧ θ ≤ 3 / 5) := by
  sorry

/-- **The hold's escape bound and the common cap (Section 7, `examples/hold.py`).** With `ρ₀ = q̄ + (1 − q̄)θ₀` and
`s = 1/100`, Proposition 7.10(b)'s bound `ρ₀^k + s (G_P − ρ₀^k)^+` is `0.0044` at three authorizers, against
`s + (1 − s)ρ₀^3 = 0.0136` without the hold, and `0.0248` at two; the common cap of Section 10 (`Veil.Panels.capAt`)
rises from `0.472` to `0.665` at three authorizers. -/
theorem worked_hold_escape :
    |(6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3 +
        1 / 100 * max (holdMax 3 2 3 1 - (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3) 0 - 44 / 10000| ≤ 5 / 10 ^ 5 ∧
      |Veil.Panels.iota3 - 136 / 10000| ≤ 5 / 10 ^ 5 ∧
      |(6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 2 +
        1 / 100 * max (holdMax 2 2 3 1 - (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 2) 0 - 248 / 10000| ≤ 5 / 10 ^ 5 ∧
      |Veil.Panels.capAt Veil.Panels.iota3 - 472 / 1000| ≤ 5 / 10000 ∧
      |Veil.Panels.capAt ((6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3 +
        1 / 100 * max (holdMax 3 2 3 1 - (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3) 0) - 665 / 1000| ≤ 5 / 10000 := by
  sorry

/-- **The hold's floor and the time it buys (Section 7, `examples/hold.py`, `examples/horizon_labels.py`).** At two
authorizers the floor of Section 10, `q = γ s m D` with `γ = 1/1000`, `s = 1/100`, `m = 6`, `D = 1`, is `6·10⁻⁵`; the
hold lowers it to `γ s G_P m D`, `8.0·10⁻⁶`. The allowance `L = 9/1000` pays for `⌊L/q⌋ = 1,128` rounds of full service
at that floor, against `L/q = 150` without the hold. In the world worst for the hold, with hazard exactly `q` in every
round, the chance `1 − (1 − q)^t` of a severe harm within `t` rounds is below `1%` through `t = 1,260` and reaches it at
`1,261` (at `168` without the hold), and reaches `10%` at `13,211` rather than `1,756`. -/
theorem worked_hold_floor :
    |1 / 1000 * (1 / 100) * holdMax 2 2 3 1 * 6 * 1 - 8 / 10 ^ 6| ≤ 5 / 10 ^ 8 ∧
      (9 / 1000 : ℝ) / (1 / 1000 * (1 / 100) * 6 * 1) = 150 ∧
      ⌊(9 / 1000 : ℝ) / (1 / 1000 * (1 / 100) * holdMax 2 2 3 1 * 6 * 1)⌋₊ = 1128 ∧
      (∀ t : ℕ, t ≤ 1260 → 1 - (1 - 1 / 1000 * (1 / 100) * holdMax 2 2 3 1 * 6 * 1) ^ t < 1 / 100) ∧
      (∀ t : ℕ, 1261 ≤ t → 1 / 100 ≤ 1 - (1 - 1 / 1000 * (1 / 100) * holdMax 2 2 3 1 * 6 * 1) ^ t) ∧
      (∀ t : ℕ, t ≤ 13210 → 1 - (1 - 1 / 1000 * (1 / 100) * holdMax 2 2 3 1 * 6 * 1) ^ t < 1 / 10) ∧
      (∀ t : ℕ, 13211 ≤ t → 1 / 10 ≤ 1 - (1 - 1 / 1000 * (1 / 100) * holdMax 2 2 3 1 * 6 * 1) ^ t) ∧
      (∀ t : ℕ, t ≤ 167 → 1 - (1 - 1 / 1000 * (1 / 100) * 6 * 1 : ℝ) ^ t < 1 / 100) ∧
      (∀ t : ℕ, 168 ≤ t → 1 / 100 ≤ 1 - (1 - 1 / 1000 * (1 / 100) * 6 * 1 : ℝ) ^ t) ∧
      (∀ t : ℕ, t ≤ 1755 → 1 - (1 - 1 / 1000 * (1 / 100) * 6 * 1 : ℝ) ^ t < 1 / 10) ∧
      (∀ t : ℕ, 1756 ≤ t → 1 / 10 ≤ 1 - (1 - 1 / 1000 * (1 / 100) * 6 * 1 : ℝ) ^ t) := by
  sorry

/-- **More plants on larger panels (Section 7, `examples/hold.py`, `examples/horizon_labels.py`).** At three authorizers,
`126` plants a batch on panels of three seats: honest seats alone halt a batch outside blind rounds with chance
`1 − (1 − ((1 − q̄)θ₀)^3)^126 < 1/10`; adversarial seats passing plants raise it to `1 − (1 − ρ₀^3)^126 = 0.37`;
`G_P = 0.0066` and the floor `q = γ s G_P m D = 4.0·10⁻⁷`; in the world worst for that hold the chance of a severe harm
reaches `1%` at round `25,318`; and the allowance `L = 9/1000` pays for `⌊L/q⌋ = 22,671` rounds of full service at that
floor. -/
theorem worked_hold_many_plants :
    1 - (1 - ((1 - 6 / 100) * (1 / 10) : ℝ) ^ 3) ^ 126 < 1 / 10 ∧
      |1 - (1 - (6 / 100 + (1 - 6 / 100) * (1 / 10) : ℝ) ^ 3) ^ 126 - 37 / 100| ≤ 5 / 1000 ∧
      |holdMax 3 3 126 1 - 66 / 10000| ≤ 5 / 10 ^ 5 ∧
      |1 / 1000 * (1 / 100) * holdMax 3 3 126 1 * 6 * 1 - 4 / 10 ^ 7| ≤ 5 / 10 ^ 9 ∧
      ⌊(9 / 1000 : ℝ) / (1 / 1000 * (1 / 100) * holdMax 3 3 126 1 * 6 * 1)⌋₊ = 22671 ∧
      (∀ t : ℕ, t ≤ 25317 → 1 - (1 - 1 / 1000 * (1 / 100) * holdMax 3 3 126 1 * 6 * 1) ^ t < 1 / 100) ∧
      (∀ t : ℕ, 25318 ≤ t → 1 / 100 ≤ 1 - (1 - 1 / 1000 * (1 / 100) * holdMax 3 3 126 1 * 6 * 1) ^ t) := by
  sorry

/-- **A request drawn again within the same state (Section 7, "The round matters"; `examples/hold_rival.py`).** At three
authorizers `G^{(j)}` is `0.077`, `0.131` and `0.173` for `j = 1, 2, 3`, and the escape bound
`ρ₀^3 + s (G^{(j)} − ρ₀^3)^+` is `0.0044`, `0.0049` and `0.0053`; it stays below a fourth authorizer's
`s + (1 − s)ρ₀^4` (the `0.0106` of the text) for every `j ≤ 116` and is above it for every `j ≥ 117`. At two
authorizers the floor `γ s G^{(2)} m D` is `1.26·10⁻⁵`, and in the world worst for the hold the chance of a severe harm
reaches `1%` at round `795`. -/
theorem worked_hold_redraw :
    |holdMax 3 2 3 2 - 131 / 1000| ≤ 5 / 10000 ∧ |holdMax 3 2 3 3 - 173 / 1000| ≤ 5 / 10000 ∧
      |(6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3 +
        1 / 100 * max (holdMax 3 2 3 2 - (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3) 0 - 49 / 10000| ≤ 5 / 10 ^ 5 ∧
      |(6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3 +
        1 / 100 * max (holdMax 3 2 3 3 - (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3) 0 - 53 / 10000| ≤ 5 / 10 ^ 5 ∧
      (∀ j : ℕ, j ≤ 116 → (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3 +
        1 / 100 * max (holdMax 3 2 3 j - (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3) 0 <
          1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 4) ∧
      (∀ j : ℕ, 117 ≤ j → 1 / 100 + (1 - 1 / 100) * (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 4 <
        (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3 +
          1 / 100 * max (holdMax 3 2 3 j - (6 / 100 + (1 - 6 / 100) * (1 / 10)) ^ 3) 0) ∧
      |1 / 1000 * (1 / 100) * holdMax 2 2 3 2 * 6 * 1 - 126 / 10 ^ 7| ≤ 5 / 10 ^ 8 ∧
      (∀ t : ℕ, t ≤ 794 → 1 - (1 - 1 / 1000 * (1 / 100) * holdMax 2 2 3 2 * 6 * 1) ^ t < 1 / 100) ∧
      (∀ t : ℕ, 795 ≤ t → 1 / 100 ≤ 1 - (1 - 1 / 1000 * (1 / 100) * holdMax 2 2 3 2 * 6 * 1) ^ t) := by
  sorry

/-! ## Section 7: the log-squared charge -/

/-- (definition) The term `1/(m ln² m)` of the log-squared charge `γ_j = 1/(Z (j+1) ln²(j+1))`. -/
def logSqTerm (m : ℕ) : ℝ := 1 / (m * Real.log m ^ 2)

/-- **The log-squared charge's tail (Section 7).** For `N ≥ 2` the terms `1/(m ln² m)` past `N` sum to at most `1/ln N`:
every partial sum `Σ_{N < m ≤ M}` is, and so is the whole tail (the terms are summable). -/
theorem logSq_tail (N : ℕ) (hN : 2 ≤ N) :
    (∀ M : ℕ, ∑ m ∈ Finset.Ioc N M, logSqTerm m ≤ 1 / Real.log N) ∧
      Summable (fun i : ℕ => logSqTerm (i + N + 1)) ∧ ∑' i : ℕ, logSqTerm (i + N + 1) ≤ 1 / Real.log N := by
  sorry

/-- **The normalizer of the log-squared charge (Section 7).** `Σ_{m ≥ 2} 1/(m ln² m)` converges, it is at least its
first term `1/(2 ln² 2) > 1.04`, and at most `1/(2 ln² 2) + 1/ln 2 < 5/2` (the tail past `2` is at most `1/ln 2`). So
`Z = 5/2`, or the `Z ≈ 2.11` of `examples/panels.py`, is an upper bound on it. -/
theorem logSq_normalizer :
    Summable (fun i : ℕ => logSqTerm (i + 2)) ∧ 104 / 100 < ∑' i : ℕ, logSqTerm (i + 2) ∧
      ∑' i : ℕ, logSqTerm (i + 2) ≤ 5 / 2 := by
  sorry

/-- **Panels under the log-squared charge (Section 7; `examples/panels.py`).** With `q_J = 1/4`, `ε_W = 1/100` and any
`Z` with `Σ_{m ≥ 2} 1/(m ln² m) ≤ Z ≤ 5/2` (such as the `Z ≈ 2.11` of the script), the charges
`γ_j = 1/(Z (j+1) ln²(j+1))` sum to at most `1`, and the `j`-th trial meets the charge `ε_W γ_j` with a unanimous panel
of `k` judges (`q_J^k ≤ ε_W γ_j`, `Veil.panel_size_iff`) exactly when `k ≥ 4` at the first trial and `k ≥ 18` at the
millionth (against `24` under `1/(j(j+1))`, `Veil.Worked.worked_panel_sizes`). -/
theorem worked_logsq_panels (Z : ℝ) (hZ : ∑' i : ℕ, logSqTerm (i + 2) ≤ Z) (hZ2 : Z ≤ 5 / 2) :
    (∀ J : ℕ, ∑ j ∈ Finset.range J, 1 / (Z * ((j + 1 + 1 : ℕ) : ℝ) * Real.log ((j + 1 + 1 : ℕ) : ℝ) ^ 2) ≤ 1) ∧
      (∀ k : ℕ, (1 / 4 : ℝ) ^ k ≤ 1 / 100 * (1 / (Z * ((1 + 1 : ℕ) : ℝ) * Real.log ((1 + 1 : ℕ) : ℝ) ^ 2)) ↔
        4 ≤ k) ∧
      (∀ k : ℕ, (1 / 4 : ℝ) ^ k ≤
        1 / 100 * (1 / (Z * ((10 ^ 6 + 1 : ℕ) : ℝ) * Real.log ((10 ^ 6 + 1 : ℕ) : ℝ) ^ 2)) ↔ 18 ≤ k) := by
  sorry

/-! ## Supplement Section S4: the example of a common level above the `m`-th largest exposure, for every weight -/

/-- **Proposition S4.1's example, for every weight `ϖ` (supplement Section S4).** Three parties, `m = 2`, `c = 1`,
records `u = 0`, demands `(1, 1, 10)` and allotment `a_t = 3`. For every `ϖ ∈ [0, 1)` (with `α = (1 − ϖ)/3`) the
allocation `e = (1, 1, 2)` is feasible, its floor is `2`, it maximizes `ϖ·ψ + α·Σ_p e'_p` over every feasible `e'` and
every floor `ψ` that `e'` meets, it is the only allocation that attains that maximum, and its second largest exposure
is `1`, below the floor. (The control `Veil.TiersControls.mth_below_floor` uses `ϖ = 1/2` only.) -/
theorem tiers_example_every_weight (ϖ : ℝ) (h0 : 0 ≤ ϖ) (h1 : ϖ < 1) :
    (∀ p, 0 ≤ (![1, 1, 2] : Fin 3 → ℝ) p) ∧ (∀ p, (![1, 1, 2] : Fin 3 → ℝ) p ≤ (![1, 1, 10] : Fin 3 → ℝ) p) ∧
      Veil.hazard 2 1 (fun _ => 0) (![1, 1, 2] : Fin 3 → ℝ) ≤ 3 ∧
      IsGreatest {ψ : ℝ | ∀ p, min ((![1, 1, 10] : Fin 3 → ℝ) p) ψ ≤ (![1, 1, 2] : Fin 3 → ℝ) p} 2 ∧
      (∀ e' : Fin 3 → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ (![1, 1, 10] : Fin 3 → ℝ) p) →
        Veil.hazard 2 1 (fun _ => 0) e' ≤ 3 → ∀ ψ : ℝ, (∀ p, min ((![1, 1, 10] : Fin 3 → ℝ) p) ψ ≤ e' p) →
          ϖ * ψ + (1 - ϖ) / 3 * ∑ p, e' p ≤ ϖ * 2 + (1 - ϖ) / 3 * ∑ p, (![1, 1, 2] : Fin 3 → ℝ) p ∧
          (ϖ * ψ + (1 - ϖ) / 3 * ∑ p, e' p = ϖ * 2 + (1 - ϖ) / 3 * ∑ p, (![1, 1, 2] : Fin 3 → ℝ) p →
            e' = ![1, 1, 2])) ∧
      Veil.Tiers.IsMth 2 (![1, 1, 2] : Fin 3 → ℝ) 1 := by
  sorry

/-! ## Section 7: the least counts of plants that certify, and where the exact test's power falls back

The test of the paper (`examples/sample_sizes.py`, `examples/power_minima.py`): `n` plants, `y` of them passed jointly;
the rate is certified below `x₀` when the exact one-sided bound at level `δ` is at most `x₀`, that is when
`P(Bin(n, x₀) ≤ y) ≤ δ`; its power at a true rate `p` is the chance of that. Every count `n` up to a cut-off is
checked exactly, in natural-number arithmetic decided by the kernel (`decide +kernel`; the largest certifying count at
each `n` is given as data and checked, with the count above it); past the cut-off a Chernoff bound with rational
parameters shows the power stays above `0.8`. -/

/-- (definition) The binomial distribution function `P(Bin(n, x) ≤ y) = Σ_{i ≤ y} C(n, i) x^i (1 − x)^{n−i}`. -/
def binCdf (n : ℕ) (x : ℝ) (y : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (y + 1), (n.choose i : ℝ) * x ^ i * (1 - x) ^ (n - i)

/-- (definition) The power of the exact test at `n` plants: the chance under the true rate `p` that the count `y`
passed jointly certifies the rate below `x₀` at level `δ`, i.e. that `binCdf n x₀ y ≤ δ`. -/
def testPower (n : ℕ) (x0 δ p : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), if binCdf n x0 i ≤ δ then (n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i) else 0

/-! ### The exact computation in natural numbers -/

/-! ### Past the cut-off: Chernoff bounds -/

/-! ### The same check with rounded terms

The exact terms of `cdfIter` have as many digits as `b^n`. The scans below carry each term rounded down and rounded
up in units of `b^n/S` (`S` a fixed power of two), which bound the exact sums from both sides; a check that passes on
the bounds passes on the exact sums. -/

/-- (definition) The counts at or above 3,065 at which the exact test's power at `p = 1/100` falls below `0.8`
again (52 counts, from 3,090 to 3,194). -/
def powerBadTwo : List ℕ :=
  [3090, 3091, 3092, 3093, 3094, 3095, 3096, 3097, 3098, 3099, 3100, 3101, 3102, 3103, 3104, 3105, 3106, 3107, 3108, 3109, 3110, 3111, 3112, 3113, 3114, 3115, 3116, 3117, 3118, 3119, 3120, 3121, 3122, 3123, 3124, 3125, 3126, 3127, 3128, 3129, 3183, 3184, 3185, 3186, 3187, 3188, 3189, 3190, 3191, 3192, 3193, 3194]

/-- **The least count that certifies 2/100 (Section 7, "What can be certified"; `examples/power_minima.py`).** With `p = 1/100` the true rate of
joint passes, the exact test of level `δ = 1/6000` certifies the rate below `x₀ = 2/100` with chance at least `0.8` at no
count of plants below `3,065`, and does at `3,065`; past it the power falls below `0.8` again exactly at the
52 counts of `powerBadTwo`, all between `3,090` and `3,194`, and at no other count. Every count below `5,343` is
checked exactly; past it a Chernoff bound (`power_tail`, with `y = ⌊3n/239⌋`, `τ = 499/500`, `υ = 1001/1000`) keeps the power
above `0.8`. -/
theorem worked_power_minima_two :
    (∀ n : ℕ, n < 3065 → testPower n (2 / 100 : ℝ) (1 / 6000) (1 / 100) < 4 / 5) ∧
      4 / 5 ≤ testPower 3065 (2 / 100 : ℝ) (1 / 6000) (1 / 100) ∧
      (∀ n : ℕ, 3065 ≤ n → (testPower n (2 / 100 : ℝ) (1 / 6000) (1 / 100) < 4 / 5 ↔ n ∈ powerBadTwo)) ∧
      powerBadTwo.length = 52 ∧ powerBadTwo.Nodup ∧ (∀ n ∈ powerBadTwo, 3090 ≤ n ∧ n ≤ 3194) := by
  sorry

/-- (definition) The counts at or above 10,010 at which the exact test's power at `p = 1/100` falls below `0.8`
again (176 counts, from 10,017 to 10,321). -/
def powerBadFifteen : List ℕ :=
  [10017, 10018, 10019, 10020, 10021, 10022, 10023, 10024, 10025, 10026, 10027, 10028, 10029, 10030, 10031, 10032, 10033, 10034, 10035, 10036, 10037, 10038, 10039, 10040, 10041, 10042, 10043, 10044, 10045, 10046, 10047, 10048, 10049, 10050, 10051, 10052, 10053, 10054, 10055, 10056, 10057, 10058, 10059, 10060, 10061, 10062, 10063, 10064, 10065, 10066, 10067, 10068, 10069, 10070, 10071, 10072, 10073, 10074, 10075, 10076, 10077, 10078, 10079, 10080, 10081, 10082, 10083, 10084, 10085, 10086, 10087, 10113, 10114, 10115, 10116, 10117, 10118, 10119, 10120, 10121, 10122, 10123, 10124, 10125, 10126, 10127, 10128, 10129, 10130, 10131, 10132, 10133, 10134, 10135, 10136, 10137, 10138, 10139, 10140, 10141, 10142, 10143, 10144, 10145, 10146, 10147, 10148, 10149, 10150, 10151, 10152, 10153, 10154, 10155, 10156, 10157, 10158, 10159, 10160, 10161, 10162, 10163, 10164, 10165, 10209, 10210, 10211, 10212, 10213, 10214, 10215, 10216, 10217, 10218, 10219, 10220, 10221, 10222, 10223, 10224, 10225, 10226, 10227, 10228, 10229, 10230, 10231, 10232, 10233, 10234, 10235, 10236, 10237, 10238, 10239, 10240, 10241, 10242, 10243, 10305, 10306, 10307, 10308, 10309, 10310, 10311, 10312, 10313, 10314, 10315, 10316, 10317, 10318, 10319, 10320, 10321]

/-- **The least count that certifies 15/1000 (Section 7, "What can be certified"; `examples/power_minima.py`).** With `p = 1/100` the true rate of
joint passes, the exact test of level `δ = 1/6000` certifies the rate below `x₀ = 15/1000` with chance at least `0.8` at no
count of plants below `10,010`, and does at `10,010`; past it the power falls below `0.8` again exactly at the
176 counts of `powerBadFifteen`, all between `10,017` and `10,321`, and at no other count. Every count below `19,258` is
checked exactly; past it a Chernoff bound (`power_tail`, with `y = ⌊1n/87⌋`, `τ = 997/1000`, `υ = 501/500`) keeps the power
above `0.8`. -/
theorem worked_power_minima_fifteen :
    (∀ n : ℕ, n < 10010 → testPower n (15 / 1000 : ℝ) (1 / 6000) (1 / 100) < 4 / 5) ∧
      4 / 5 ≤ testPower 10010 (15 / 1000 : ℝ) (1 / 6000) (1 / 100) ∧
      (∀ n : ℕ, 10010 ≤ n → (testPower n (15 / 1000 : ℝ) (1 / 6000) (1 / 100) < 4 / 5 ↔ n ∈ powerBadFifteen)) ∧
      powerBadFifteen.length = 176 ∧ powerBadFifteen.Nodup ∧ (∀ n ∈ powerBadFifteen, 10017 ≤ n ∧ n ≤ 10321) := by
  sorry

/-- **A band in place of a load (supplement Section S5, after Proposition S5.3; `examples/betting_null.py`).** When the
selected plants pass jointly with chance `1/100`, `3,065` of them certify "below `2/100`" at level `δ_s = 1/6000` with
chance `0.81` (it is `0.8127`). -/
theorem worked_band_power : |testPower 3065 (2 / 100 : ℝ) (1 / 6000) (1 / 100) - 81 / 100| ≤ 5 / 1000 := by
  sorry

/-! ## Supplement Section S5: Proposition S5.2's worked levels -/

/-- **Proposition S5.2's worked example (supplement Section S5; `examples/burden_math.py`).** Section 10's round at two
authorizers (`γ = 1/1000`, `s = 1/100`, `ρ_A = 77/500`, `ῑ_2 = s + (1 − s)ρ_A^2`, `m = 6` units of which `m_P = 5`
removal-backed, records `U`, allowance `L = 9/1000`, `T = 100`, `M = 5`) and the worked removal's power `g`
(`Veil.MeasuredII.worked_g_eq`), with `κ = (1 − ῑ_2) g` and `κ' = (1 − ρ_A^2) g`: the common level is `0.290` with the
ledger alone, `L/(T(γῑ_2 m + U))`; `0.621` with removal and the foresight premise, `L/(T(γῑ_2 + U) + Mγῑ_2/κ)`; and `0.464`
under Proposition S5.2, `L/(T(γ s m_P + γῑ_2 + U) + Mγρ_A^2/κ')`. The break-even horizon is `1.43` rounds both as
`M/(m_P κ)` and as `M/(m_P (1 − s) κ')`. With no records, no room and the unit of unlinked names closed, the ledger alone
serves full demand for `L/(γῑ_2 m) = 44.8` rounds, and removal under Proposition S5.2 for
`(L − Mγρ_A^2/κ')/(γ s m) = 147.2` rounds. The margin of removal over the ledger, `T m_P κ/M`, is `69.8`, a factor of
seventy. -/
theorem worked_removal_robust :
    let g : ℝ := (1 - 1 / 10 ^ 4) *
      ∑ j ∈ Finset.Icc 10 12, ((12 : ℕ).choose j : ℝ) * (423 / 500) ^ j * (77 / 500) ^ (12 - j)
    let κ : ℝ := (1 - Veil.Panels.iota2) * g
    let κ' : ℝ := (1 - (77 / 500) ^ 2) * g
    |9 / 1000 / (100 * (1 / 1000 * Veil.Panels.iota2 * 6 + Veil.Panels.recU)) - 2904 / 10000| ≤ 5 / 10 ^ 5 ∧
      |9 / 1000 / (100 * (1 / 1000 * Veil.Panels.iota2 + Veil.Panels.recU) + 5 * (1 / 1000 * Veil.Panels.iota2) / κ) -
        6212 / 10000| ≤ 5 / 10 ^ 5 ∧
      |9 / 1000 / (100 * (1 / 1000 * (1 / 100) * 5 + 1 / 1000 * Veil.Panels.iota2 + Veil.Panels.recU) +
        5 * (1 / 1000 * (77 / 500) ^ 2) / κ') - 4635 / 10000| ≤ 5 / 10 ^ 5 ∧
      |5 / (5 * κ) - 1433 / 1000| ≤ 5 / 10 ^ 4 ∧ |5 / (5 * (1 - 1 / 100) * κ') - 1433 / 1000| ≤ 5 / 10 ^ 4 ∧
      |9 / 1000 / (1 / 1000 * Veil.Panels.iota2 * 6) - 448 / 10| ≤ 5 / 100 ∧
      |(9 / 1000 - 5 * (1 / 1000 * (77 / 500) ^ 2) / κ') / (1 / 1000 * (1 / 100) * 6) - 1472 / 10| ≤ 5 / 100 ∧
      |100 * 5 * κ / 5 - 698 / 10| ≤ 5 / 100 := by
  sorry

/-- (definition) One round of the exact dynamic program of `examples/burden_math.py` (section 2): `V l` is the largest
chance of a harm within the rounds to go with `l` lives left; the round is blind with chance `sb`; an attempt in a blind
round harms with chance `eb` and is never caught; in a clear round it harms with chance `ec` and costs a life with
chance `kc`; the adversary sees whether the round is blind before it chooses to attempt or wait. The list holds
`V 0, …, V M`. -/
def foresightStep (sb eb ec kc : ℚ) (V : List ℚ) : List ℚ :=
  0 :: List.zipWith (fun v vprev => sb * max v (eb + (1 - eb) * v) +
    (1 - sb) * max v (ec + kc * vprev + (1 - ec - kc) * v)) V.tail V

/-- (definition) The program over `T` rounds, from `V = 0` with `M` lives. -/
def foresightValue (sb eb ec kc : ℚ) (M T : ℕ) : ℚ :=
  ((foresightStep sb eb ec kc)^[T] (List.replicate (M + 1) 0)).getLast?.getD 0

/-- **The worst adversary that sees each round's state (supplement Section S5, after Proposition S5.2;
`examples/burden_math.py`).** In the instance `T = 100`, `M = 5`, `s = 1/100`, `γθ = 4/10`, `ρ_A^2 = (77/500)^2` and
removal chance `r = 72/100` given a clear round's attempt (`κ' = (1 − ρ_A^2) r`), the exact program's value is `0.371`;
it exceeds Proposition 7.13's bound `1 − (κ/(η + κ))^M = 0.091` (with `ι = s + (1 − s)ρ_A^2`, `η = γθι`,
`κ = (1 − ι) r`), and stays within Proposition S5.2's `T s γθ + M η'/κ'` (`η' = γθρ_A^2`). -/
theorem worked_foresight_program :
    let ρ2 : ℚ := (77 / 500) ^ 2
    let ι : ℚ := 1 / 100 + (1 - 1 / 100) * ρ2
    let V := foresightValue (1 / 100) (4 / 10) (4 / 10 * ρ2) ((1 - ρ2) * (72 / 100)) 5 100
    |V - 371 / 1000| ≤ 5 / 10000 ∧
      |1 - ((1 - ι) * (72 / 100) / (4 / 10 * ι + (1 - ι) * (72 / 100))) ^ 5 - 91 / 1000| ≤ 5 / 10000 ∧
      1 - ((1 - ι) * (72 / 100) / (4 / 10 * ι + (1 - ι) * (72 / 100))) ^ 5 < V ∧
      V ≤ 100 * (1 / 100) * (4 / 10) + 5 * (4 / 10 * ρ2) / ((1 - ρ2) * (72 / 100)) := by
  sorry

/-! ## Supplement Section S5: the conditional law of an independent draw, and values computed from bins -/

/-- **Proposition S5.3, independent draws give the law the premise asks for.** Let one selected round's record be a
past `h` and a load `x`, with joint law `μ h · ν x` (the pool's state drawn independently of the past). Then for every
past of positive chance the conditional law of the load given that past is `ν`; so when `ν` puts its weight on loads at
least `ℓ*` and the chance `f` that all `k` pass is nondecreasing in the load, the chance given that past that all `k`
pass is at least `f ℓ*` (`Veil.MeasuredII.monotone_load_premise`). -/
theorem independent_draw_conditional {H X : Type} [Fintype H] [Fintype X] (μ : H → ℝ) (ν : X → ℝ) (load : X → ℝ)
    (f : ℝ → ℝ) (hf : Monotone f) (lstar : ℝ) (hν0 : ∀ x, 0 ≤ ν x) (hν1 : ∑ x, ν x = 1)
    (hsel : ∀ x, lstar ≤ load x) (h : H) (hμ : 0 < μ h) :
    (∀ x, μ h * ν x / ∑ x', μ h * ν x' = ν x) ∧
      f lstar ≤ ∑ x, (μ h * ν x / ∑ x', μ h * ν x') * f (load x) := by
  sorry

/-- **A value computed from bins is a lower bound (supplement Section S5, "Which inputs move a decision").** With
decisions `d`, values `w x ≥ 0` of an input's values `x`, utility `U d x` and bins `bin x`, deciding after learning
the bin is worth at most deciding after learning the input:
`Σ_b max_d Σ_{x ∈ b} w x U d x ≤ Σ_x w x max_d U d x`. -/
theorem bins_value_le {D X B : Type} [Fintype D] [Nonempty D] [Fintype X] [DecidableEq B] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (U : D → X → ℝ) (bin : X → B) (bins : Finset B) (hb : ∀ x, bin x ∈ bins) :
    ∑ b ∈ bins, Finset.univ.sup' Finset.univ_nonempty (fun d => ∑ x ∈ Finset.univ.filter (fun x => bin x = b),
        w x * U d x) ≤
      ∑ x, w x * Finset.univ.sup' Finset.univ_nonempty (fun d => U d x) := by
  sorry

/-- **The bins' value is no upper bound (supplement Section S5).** One bin holding two equal groups with opposite best
decisions (stake `1`): deciding after learning the bin is worth nothing over deciding blind, `max(1/2, 1/2) − 1/2 = 0`,
while learning the input is worth half the stake, `(1/2)·1 + (1/2)·1 − 1/2 = 1/2`. -/
theorem bins_value_not_upper :
    max ((1 / 2 : ℝ) * 1 + 1 / 2 * 0) (1 / 2 * 0 + 1 / 2 * 1) - max ((1 / 2 : ℝ) * 1 + 1 / 2 * 0) (1 / 2 * 0 + 1 / 2 * 1)
      = 0 ∧
      (1 / 2 : ℝ) * max 1 0 + 1 / 2 * max 0 1 - max ((1 / 2 : ℝ) * 1 + 1 / 2 * 0) (1 / 2 * 0 + 1 / 2 * 1) = 1 / 2 := by
  sorry

/-! ## Proposition 10.17(2): Ville's inequality on records of independent draws

A record is a list of draws, its first draw first; the draws are independent, each with the weights `p`. A process is
a value for every record. Its chance of reaching `c` within `T` draws is computed in two ways, along the tree of
records (`reachChance`) and over the records of `T` draws (`prefixChance`), and the two agree (`reach_eq_prefix`). -/

section Ville

variable {Ω : Type} [Fintype Ω]

/-- (definition) The chance that the process `M` reaches `c` within the next `T` draws, computed along the tree of
records: `1` if it is at `c` or above now, and otherwise the weighted chance after one more draw. -/
def reachChance (p : Ω → ℝ) (c : ℝ) : ℕ → (List Ω → ℝ) → ℝ
  | 0, M => if c ≤ M [] then 1 else 0
  | T + 1, M => if c ≤ M [] then 1 else ∑ b, p b * reachChance p c T (fun l => M (b :: l))

/-- (definition) The chance, over the records of `T` independent draws with weights `p`, that some prefix of the
record (its first `n ≤ T` draws) is in the set `E`. -/
def prefixChance (p : Ω → ℝ) (E : List Ω → Bool) (T : ℕ) : ℝ :=
  ∑ r : Fin T → Ω, (∏ i, p (r i)) * if (List.range (T + 1)).any (fun n => E ((List.ofFn r).take n)) then 1 else 0

/-- **The two chances agree.** Along the tree of records, the chance that `M` reaches `c` within `T` draws is the
chance over the records of `T` independent draws (weights `p`, summing to `1`) that some prefix has `M ≥ c`. -/
theorem reach_eq_prefix (p : Ω → ℝ) (hp1 : ∑ b, p b = 1) (c : ℝ) :
    ∀ (T : ℕ) (M : List Ω → ℝ), reachChance p c T M = prefixChance p (fun l => decide (c ≤ M l)) T := by
  sorry

/-- **Ville's inequality along the tree, finite horizon.** A nonnegative process `M` whose weighted value after one more
draw is at most its value now (a nonnegative supermartingale under the weights `p`) reaches `c > 0` within `T` draws
with chance at most `M([])/c`: `c · reachChance ≤ M []`. -/
theorem ville_reach (p : Ω → ℝ) (hp : ∀ b, 0 ≤ p b) (c : ℝ) (hc : 0 < c) :
    ∀ (T : ℕ) (M : List Ω → ℝ), (∀ l, 0 ≤ M l) → (∀ l, ∑ b, p b * M (l ++ [b]) ≤ M l) →
      c * reachChance p c T M ≤ M [] := by
  sorry

/-- **Ville's inequality, finite horizon (Proposition 10.17(2)).** Under independent draws with weights `p` (nonnegative,
summing to `1`), a nonnegative supermartingale `M` reaches `c > 0` at some record of at most `T` draws with chance at
most `M([])/c`, for every horizon `T`; the bound does not depend on `T`. -/
theorem ville_finite (p : Ω → ℝ) (hp : ∀ b, 0 ≤ p b) (hp1 : ∑ b, p b = 1) (c : ℝ) (hc : 0 < c) (M : List Ω → ℝ)
    (hM0 : ∀ l, 0 ≤ M l) (hsup : ∀ l, ∑ b, p b * M (l ++ [b]) ≤ M l) (T : ℕ) :
    prefixChance p (fun l => decide (c ≤ M l)) T ≤ M [] / c := by
  sorry

/-- (definition) The weights of one draw when the rate of events is `x`: an event (`true`) with chance `x`. -/
def drawWeight (x : ℝ) (b : Bool) : ℝ := if b then x else 1 - x

/-- (definition) Proposition 10.17(2)'s first sequence: `1 − δ^{1/n}` on a clean record of `n ≥ 1` draws, and `1` on the
empty record and from the first event on. -/
def cleanBound (δ : ℝ) (l : List Bool) : ℝ :=
  if l.isEmpty || l.any id then 1 else 1 - δ ^ ((1 : ℝ) / l.length)

/-- **Proposition 10.17(2), the first sequence is valid at every count at once.** For every rate `x ∈ (0, 1)` and every
horizon `T`, the chance under independent draws at rate `x` that the bound `cleanBound δ` lies below `x` at some count
`n ≤ T` is at most `δ` (Ville's inequality for `(1 − x)^{−n}` on the clean record, `0` after an event). -/
theorem cleanBound_valid (δ x : ℝ) (hδ0 : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) (T : ℕ) :
    prefixChance (drawWeight x) (fun l => decide (cleanBound δ l < x)) T ≤ δ := by
  sorry

/-- (definition) The uniform mixture over the rate `q ∈ [0, 1]` of the likelihood ratios of a record against the rate
`x`: `∫₀¹ Π (q/x if an event, (1 − q)/(1 − x) if not) dq`. -/
def mixtureMart (x : ℝ) (l : List Bool) : ℝ :=
  ∫ q in (0 : ℝ)..1, (l.map fun b => if b then q / x else (1 - q) / (1 - x)).prod

/-- **Proposition 10.17(2), the mixture's sequence is valid at every count at once.** For every rate `x ∈ (0, 1)` and
every horizon `T`, the chance under independent draws at rate `x` that the uniform mixture `mixtureMart x` reaches
`1/δ` (so that its bound lies below `x`) at some count `n ≤ T` is at most `δ`. -/
theorem mixture_valid (δ x : ℝ) (hδ0 : 0 < δ) (hx0 : 0 < x) (hx1 : x < 1) (T : ℕ) :
    prefixChance (drawWeight x) (fun l => decide (1 / δ ≤ mixtureMart x l)) T ≤ δ := by
  sorry

end Ville

/-! ### Ville's inequality on the infinite sequence of draws -/

section VilleLimit

open MeasureTheory

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- **Ville's inequality (Proposition 10.17(2)).** Under the law of an infinite sequence of independent draws, each with
law `P`, a nonnegative supermartingale `M` under the weights of `P` ever reaches `c > 0` with chance at most `M([])/c`.
The finite horizons of `ville_finite` pass to the limit: the event is the increasing union of its finite-horizon parts. -/
theorem ville (P : PMF Ω) (c : ℝ) (hc : 0 < c) (M : List Ω → ℝ) (hM0 : ∀ l, 0 ≤ M l)
    (hsup : ∀ l, ∑ b, (P b).toReal * M (l ++ [b]) ≤ M l) :
    Measure.infinitePi (fun _ : ℕ => P.toMeasure) {ω | ∃ n, c ≤ M (List.ofFn fun i : Fin n => ω i)} ≤
      ENNReal.ofReal (M [] / c) := by
  sorry

end VilleLimit

/-! ## Proposition S5.6(3): the probability integral transform -/

section Transform

open MeasureTheory ProbabilityTheory

/-- **The probability integral transform.** If a law `μ` on the reals has a continuous distribution function `F`, then
`F(X) ≤ u` has chance `u` for every `u ≤ 1` (and `0` for `u < 0`). -/
theorem pit_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hF : Continuous (cdf μ)) (u : ℝ) (hu1 : u ≤ 1) :
    μ {x | cdf μ x ≤ u} = ENNReal.ofReal u := by
  sorry

/-- **Proposition S5.6(3), `F(M)` is the largest of `n` independent uniforms.** If `n ≥ 1` statistics are independent
with one law `μ` whose distribution function `F` is continuous, then `F(M)`, `M` the largest of them, has the law of the
largest of `n` independent uniforms on `[0, 1]`. -/
theorem pit_max (μ : Measure ℝ) [IsProbabilityMeasure μ] (hF : Continuous (cdf μ)) (n : ℕ) (hn : 0 < n) :
    (Measure.pi fun _ : Fin n => μ).map
        (fun x => cdf μ (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x)) =
      (Measure.pi fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) 1)).map
        (fun x => Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) x) := by
  sorry

end Transform

/-! ## Proposition 10.2's layer cake as a sum over levels (the Choquet form of the round's hazard) -/

section Choquet

/-- (definition) The level just below `y` among the levels `s`, or `0` when none is below `y`. -/
def predLevel (s : Finset ℝ) (y : ℝ) : ℝ := (insert 0 (s.filter (· < y))).max' (Finset.insert_nonempty _ _)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition 10.2, the round's hazard in Choquet form.** For `m ≤ n` and a nonnegative allocation `z`, the hazard
`c·Top_m(z) + Σ_p u_p z_p` is the sum over the distinct positive levels `y` of `z` of the step `y − y⁻` (`y⁻` the level
below, or `0`) times the capacity `c·min(|T|, m) + Σ_{p ∈ T} u_p` of the set `T` of parties at level `y` or above. -/
theorem hazard_eq_choquet (m : ℕ) (c : ℝ) (u z : ι → ℝ) (hz : ∀ p, 0 ≤ z p) (hm : m ≤ Fintype.card ι) :
    hazard m c u z = ∑ y ∈ (Finset.univ.image z).filter (0 < ·),
      (y - predLevel ((Finset.univ.image z).filter (0 < ·)) y) *
        (c * ((min (Finset.univ.filter (y ≤ z ·)).card m : ℕ) : ℝ) + ∑ p ∈ Finset.univ.filter (y ≤ z ·), u p) := by
  sorry

end Choquet

end

end Veil.MeasuredIII
