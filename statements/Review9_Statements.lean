/-
veil: W24, what the paper left to citation or to exact computation (Sections 10 and 11, the closing remarks on what
the Lean checks). STATEMENTS, 6 December 2026.
Every proof here is `sorry`. The proof file `Veil/Review9.lean` repeats every definition and statement word for word,
helper lemmas included. This file was made from the proof file by replacing each proof with `sorry`.
A law of the infinite paths exists for every process (the Ionescu-Tulcea theorem, which the paper cited); Section 10's
worked round at the allotment `9 × 10⁻⁵` and the cap rule at its best allotment; the mean times to a capture at
`m* = 7` after Proposition 10.21(b); Proposition 10.13(a), a least plan of a convex hazard has a subgradient normal to
the box (the step the paper took from convex analysis).
-/
import Veil.LedgerForever
import Veil.Frontier
import Mathlib.Probability.ProductMeasure

open scoped BigOperators ENNReal

open MeasureTheory

namespace Veil.Review9

open Veil

noncomputable section

/-! ## A. A law of the paths exists for every process -/

section PathLaw

variable {α : Type} [Fintype α]

/-- (helper) The law of the round after `h`, listed along an enumeration `e` of the outcomes: the `i`-th weight is the
chance of the `i`-th outcome, and `0` past the last. -/
def wt (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (i : ℕ) : ℝ :=
  if hi : i < Fintype.card α then P.law h (e.symm ⟨i, hi⟩) else 0

/-- (helper) The left end of the cell of `x` after `h`: the chances of the outcomes listed before `x`. -/
def lo (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (x : α) : ℝ :=
  ∑ i ∈ Finset.range (e x), wt P e h i

/-- (helper) The cell of `x` after `h`: an interval of `[0, 1)` whose length is the chance of `x` after `h`. -/
def cell (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (x : α) : Set ℝ :=
  Set.Ico (lo P e h x) (lo P e h x + P.law h x)

/-- (helper) The weights are nonnegative. -/
theorem wt_nonneg (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (i : ℕ) : 0 ≤ wt P e h i := by
  sorry

/-- (helper) The weight at the place of `x` is the chance of `x`. -/
theorem wt_self (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (x : α) :
    wt P e h (e x) = P.law h x := by
  sorry

/-- (helper) The weights add up to one. -/
theorem wt_sum (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) :
    ∑ i ∈ Finset.range (Fintype.card α), wt P e h i = 1 := by
  sorry

/-- (helper) The partial sums of the weights do not fall. -/
theorem psum_mono (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ Finset.range j, wt P e h i ≤ ∑ i ∈ Finset.range k, wt P e h i := by
  sorry

/-- (helper) The right end of the cell of `x` is the partial sum through `x`. -/
theorem lo_add (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (x : α) :
    lo P e h x + P.law h x = ∑ i ∈ Finset.range ((e x : ℕ) + 1), wt P e h i := by
  sorry

/-- (helper) Each cell lies in `[0, 1)`. -/
theorem cell_subset (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (x : α) :
    cell P e h x ⊆ Set.Ico 0 1 := by
  sorry

/-- (helper) No number lies in two cells. -/
theorem cell_unique (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) {u : ℝ} {x y : α}
    (hx : u ∈ cell P e h x) (hy : u ∈ cell P e h y) : x = y := by
  sorry

/-- (helper) Every number of `[0, 1)` lies in some cell. -/
theorem cell_cover (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∃ x, u ∈ cell P e h x := by
  sorry

open Classical in
/-- (helper) The outcome drawn after `h` from the number `u`: the outcome whose cell holds `u`, and `x₀` when no cell
holds it (outside `[0, 1)`). -/
def sample (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α) (h : List α) (u : ℝ) : α :=
  if hx : ∃ x, u ∈ cell P e h x then hx.choose else x₀

/-- (helper) On `[0, 1)` the outcome drawn is `x` exactly when `u` lies in the cell of `x`. -/
theorem sample_eq_iff (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α) (h : List α) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u < 1) (x : α) : sample P e x₀ h u = x ↔ u ∈ cell P e h x := by
  sorry

/-- (helper) A cell is measurable. -/
theorem measurableSet_cell (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (x : α) :
    MeasurableSet (cell P e h x) := by
  sorry

/-- (helper) The draw is measurable in `u`. -/
theorem measurableSet_sample [MeasurableSpace α] (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α)
    (h : List α) (x : α) : MeasurableSet (sample P e x₀ h ⁻¹' {x}) := by
  sorry

/-- (helper) The history of the first `t` rounds drawn from the numbers `U`, newest first. -/
def histU (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α) (U : ℕ → ℝ) : ℕ → List α
  | 0 => []
  | t + 1 => sample P e x₀ (histU P e x₀ U t) (U t) :: histU P e x₀ U t

/-- (helper) The path drawn from the numbers `U`: round `t` draws from `U t` after the history drawn so far. -/
def pathU (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α) (U : ℕ → ℝ) (t : ℕ) : α :=
  sample P e x₀ (histU P e x₀ U t) (U t)

/-- (helper) The history of the drawn path is the history drawn. -/
theorem pathHist_pathU (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α) (U : ℕ → ℝ) :
    ∀ t, LedgerForever.pathHist (pathU P e x₀ U) t = histU P e x₀ U t := by
  sorry

/-- (helper) The events "the first `t` rounds drew `l`" are measurable. -/
theorem measurableSet_histU (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α) [MeasurableSpace α] :
    ∀ (t : ℕ) (l : List α), MeasurableSet {U : ℕ → ℝ | histU P e x₀ U t = l} := by
  sorry

/-- (helper) The drawn path is a measurable function of the numbers. -/
theorem measurable_pathU [MeasurableSpace α] (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α) :
    Measurable (pathU P e x₀) := by
  sorry

/-- (helper) The cells of the rounds of `h`: round `i < |h|` gets the cell, after the first `i` outcomes of `h`, of
its `i`-th outcome; every later round, every number. -/
def cells (P : Process α) (e : α ≃ Fin (Fintype.card α)) : List α → ℕ → Set ℝ
  | [], _ => Set.univ
  | x :: h, i => if i = h.length then cell P e h x else cells P e h i

/-- (helper) The cells of the rounds are measurable. -/
theorem measurableSet_cells (P : Process α) (e : α ≃ Fin (Fintype.card α)) :
    ∀ (h : List α) (i : ℕ), MeasurableSet (cells P e h i) := by
  sorry

/-- (helper) With every number in `[0, 1)`, the first `|h|` rounds draw `h` exactly when each of those rounds' numbers
lies in its cell. -/
theorem histU_eq_iff (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α) (U : ℕ → ℝ)
    (hU : ∀ i, U i ∈ Set.Ico (0 : ℝ) 1) :
    ∀ h : List α, histU P e x₀ U h.length = h ↔ ∀ i < h.length, U i ∈ cells P e h i := by
  sorry

/-- (helper) The uniform law on `[0, 1)`. -/
def unif : Measure ℝ := volume.restrict (Set.Ico 0 1)

/-- (helper) The uniform law on `[0, 1)` is a probability measure. -/
instance unif_isProb : IsProbabilityMeasure unif :=
  ⟨by simp [unif]⟩

/-- (helper) A cell has the chance of its outcome under the uniform law. -/
theorem unif_cell (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (x : α) :
    unif (cell P e h x) = ENNReal.ofReal (P.law h x) := by
  sorry

/-- (helper) The chance of a history is nonnegative. -/
theorem mass_nonneg (P : Process α) : ∀ h : List α, 0 ≤ Measured.mass P h := by
  sorry

/-- (helper) The numbers of the first `|h|` rounds lie in their cells with chance the chance of `h`. -/
theorem infinitePi_cells (P : Process α) (e : α ≃ Fin (Fintype.card α)) :
    ∀ h : List α, Measure.infinitePi (fun _ : ℕ => unif) (Set.pi (↑(Finset.range h.length)) (cells P e h)) =
      ENNReal.ofReal (Measured.mass P h) := by
  sorry

/-- (helper) Every number lies in `[0, 1)` with chance one. -/
theorem infinitePi_Ico_compl :
    Measure.infinitePi (fun _ : ℕ => unif) {U : ℕ → ℝ | ∀ i, U i ∈ Set.Ico (0 : ℝ) 1}ᶜ = 0 := by
  sorry

/-- **A law of the paths exists for every process (the Ionescu-Tulcea theorem, as `Veil.LedgerForever` cites it).**
For every process `P` on a finite set of round outcomes there is a probability measure on the infinite paths whose
finite-dimensional laws are those of `P`: the chance that a path begins with the history `h` is the chance of `h` under
`P`. It is the law of the path drawn round by round, each outcome from an independent uniform number in `[0, 1)` cut
into intervals of lengths the chances given the history so far. -/
theorem pathLaw_exists [MeasurableSpace α] [MeasurableSingletonClass α] (P : Process α) :
    ∃ μ : Measure (ℕ → α), IsProbabilityMeasure μ ∧ LedgerForever.IsPathLaw P μ := by
  sorry

/-- **Theorem 5.1 for `T = ∞`, on a law of the paths that exists.** For every process there is a probability measure
on the infinite paths with the process's finite-dimensional laws, and on it, under cover and spend with the
certificates holding at the start, the chance of a severe harm in some round, ever, is at most the chance that the
certificates fail after some round, ever, plus `L₀` (`Veil.LedgerForever.ledger_paths`). -/
theorem ledger_paths_exists [MeasurableSpace α] [MeasurableSingletonClass α] (P : Process α)
    (harm : List α → α → Bool) (G : List α → Bool) (L₀ : ℝ) (a : List α → ℝ)
    (hcover : ∀ h, Reach P h → G h = true → harmNext P harm h ≤ a h)
    (hspend : ∀ h, Reach P h → G h = true → a h ≤ remaining L₀ a h) (hG : G [] = true) :
    ∃ μ : Measure (ℕ → α), IsProbabilityMeasure μ ∧ LedgerForever.IsPathLaw P μ ∧
      μ.real {ω | ∃ t, harm (LedgerForever.pathHist ω t) (ω t) = true} ≤
        μ.real {ω | ∃ t, G (LedgerForever.pathHist ω (t + 1)) = false} + L₀ := by
  sorry

end PathLaw

/-! ## B. Section 10's worked round at the allotment `9 × 10⁻⁵`, and the cap rule at its best allotment -/

section Round

open Veil.Frontier

/-- (helper) Every party served at the common level `θ`: the total hazard of the worked round (ninety records at `10⁻⁷`
and ten at `10⁻⁵`, unit demands, `m = 6`, outside hazard `h̄` a unit of unserved demand) is
`(6c + U)·θ + 100·h̄·(1 − θ)`, with `U = 90·10⁻⁷ + 10·10⁻⁵` the records' sum. -/
theorem cap_total (c h θ : ℝ) :
    totalHazard 6 c recB (fun _ => h) (fun _ => 1) (fun _ => θ) =
      (6 * c + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) * θ + 100 * h * (1 - θ) := by
  sorry

/-- **The worked round at the allotment `9 × 10⁻⁵` (Section 10, worked example; `examples/values.py`).** With
`c = γῑ`, `γ = 1/1000`, `ῑ = 1/100 + (99/100)(77/500)²` (two authorizers), the common cap `a/(cm + U)` at
`a = 9 × 10⁻⁵`, `m = 6` and `U = 90·10⁻⁷ + 10·10⁻⁵` is `θ = 1125000/3873413`; with every party served at `θ` and the
outside hazard `h̄ = 5 × 10⁻⁶`, the total hazard is `(6c + U)θ + 100h̄(1 − θ)`, within `5 × 10⁻⁷` of `4.45 × 10⁻⁴`. -/
theorem worked_total_at_allotment (c : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) :
    9 / 10 ^ 5 / (6 * c + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) = 1125000 / 3873413 ∧
      totalHazard 6 c recB (fun _ => 5 / 10 ^ 6) (fun _ => 1) (fun _ => 1125000 / 3873413) =
        (6 * c + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) * (1125000 / 3873413) +
          100 * (5 / 10 ^ 6) * (1 - 1125000 / 3873413) ∧
      |totalHazard 6 c recB (fun _ => 5 / 10 ^ 6) (fun _ => 1) (fun _ => 1125000 / 3873413) - 445 / 10 ^ 6| ≤
        5 / 10 ^ 7 := by
  sorry

/-- **The cap rule over all hundred at its best allotment (Section 10, worked example; `examples/values.py`).** Every
allotment of the cap rule serves each party the same share `θ ∈ [0, 1]`, and the total hazard is affine in `θ`. At
`h̄ = 5 × 10⁻⁶` the least over `θ` is at `θ = 1`, serving all, total `6c + U` (`3.10 × 10⁻⁴`); at `h̄ = 3 × 10⁻⁶` it
is at `θ = 0`, serving no one, total `100h̄ = 3.0 × 10⁻⁴`. -/
theorem worked_cap_rule_best (c : ℝ) (hc : c = 1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500) ^ 2)) :
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      totalHazard 6 c recB (fun _ => 5 / 10 ^ 6) (fun _ => 1) (fun _ => 1) ≤
        totalHazard 6 c recB (fun _ => 5 / 10 ^ 6) (fun _ => 1) (fun _ => θ)) ∧
    (∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      totalHazard 6 c recB (fun _ => 3 / 10 ^ 6) (fun _ => 1) (fun _ => 0) ≤
        totalHazard 6 c recB (fun _ => 3 / 10 ^ 6) (fun _ => 1) (fun _ => θ)) ∧
    totalHazard 6 c recB (fun _ => 3 / 10 ^ 6) (fun _ => 1) (fun _ => 0) = 3 / 10 ^ 4 := by
  sorry

/-- **No number of authorizers takes the allotment of serving all below `mγs + U` (Section 10, worked example;
`examples/installation.py`).** With `γ = 1/1000`, `m = 6`, `s = 1/100`, `ρ_A = 77/500` and `U = 90·10⁻⁷ + 10·10⁻⁵`, the
inside hazard of serving all at `k` authorizers is `6γῑ_k + U` with `ῑ_k = s + (1 − s)ρ_A^k`; for every `k` it is at
least `6γs + U = 1.69 × 10⁻⁴`. -/
theorem serve_all_floor :
    (∀ k : ℕ, 169 / 10 ^ 6 ≤ 6 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500 : ℝ) ^ k)) +
      (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) ∧
      6 * (1 / 1000 * (1 / 100 : ℝ)) + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) = 169 / 10 ^ 6 := by
  sorry

end Round

/-! ## C. Proposition 10.21(b), worked: the mean time to a capture at `m* = 7` -/

section MeanTime

/-- The chance, in one round of Proposition 10.21(b)'s chain below the threshold, of moving from `i` units present to
`j`: `s` of the `i` keep their seats (each with chance `1 − τ`, independently) and `j − s` enter (Poisson with mean
`b`). -/
def stay (τ b : ℝ) (i j : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (min i j + 1),
    (i.choose s : ℝ) * (1 - τ) ^ s * τ ^ (i - s) * (Real.exp (-b) * b ^ (j - s) / ((j - s).factorial : ℝ))

/-- (helper) The chances of the chain are nonnegative. -/
theorem stay_nonneg (τ b : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hb : 0 ≤ b) (i j : ℕ) : 0 ≤ stay τ b i j := by
  sorry

/-- (helper) A maximum principle: with `P ≥ 0` and a positive `V` that `P` lowers strictly (`P V < V`), every `W`
with `W ≤ P W` is at most `0`. -/
theorem le_zero_of_le_mul {n : ℕ} (P : Fin n → Fin n → ℝ) (hP : ∀ i j, 0 ≤ P i j) (V : Fin n → ℝ)
    (hV : ∀ i, 0 < V i) (hPV : ∀ i, ∑ j, P i j * V j < V i) (W : Fin n → ℝ) (hW : ∀ i, W i ≤ ∑ j, P i j * W j) :
    ∀ i, W i ≤ 0 := by
  sorry

/-- (helper) A solution of `T = 1 + P T` lies between a subsolution `U ≤ 1 + P U` and a positive supersolution
`V ≥ 1 + P V`. -/
theorem between {n : ℕ} (P : Fin n → Fin n → ℝ) (hP : ∀ i j, 0 ≤ P i j) (T U V : Fin n → ℝ)
    (hT : ∀ i, T i = 1 + ∑ j, P i j * T j) (hV0 : ∀ i, 0 < V i) (hV : ∀ i, 1 + ∑ j, P i j * V j ≤ V i)
    (hU : ∀ i, U i ≤ 1 + ∑ j, P i j * U j) : ∀ i, U i ≤ T i ∧ T i ≤ V i := by
  sorry

/-- (helper) A supersolution of the mean times at `τ = b = 1/100`: the exact rational solution with `e^{−b}` replaced
by an upper bound, raised by a relative `10⁻⁵` and rounded up to six decimals. -/
def supTen : Fin 7 → ℝ :=
  ![242921.522869, 242822.022711, 242623.022396, 242125.521609, 240533.519070, 234066.009257, 201640.371534]

/-- (helper) A subsolution of the mean times at `τ = b = 1/100`: the exact rational solution with `e^{−b}` replaced by
a lower bound, lowered by a relative `10⁻⁵` and rounded down to six decimals. -/
def subTen : Fin 7 → ℝ :=
  ![242916.664486, 242817.166318, 242618.169984, 242120.679146, 240528.708447, 234061.327983, 201636.338766]

/-- (helper) `supTen` is a supersolution: `1 + P V ≤ V`, row by row. -/
theorem supTen_sup : ∀ i : Fin 7, 1 + ∑ j : Fin 7, stay (1 / 100) (1 / 100) i j * supTen j ≤ supTen i := by
  sorry

/-- (helper) `subTen` is a subsolution: `U ≤ 1 + P U`, row by row. -/
theorem subTen_sub : ∀ i : Fin 7, subTen i ≤ 1 + ∑ j : Fin 7, stay (1 / 100) (1 / 100) i j * subTen j := by
  sorry

/-- **Section 10, terms that end, worked: the mean time at `m* = 7` (after Proposition 10.21(b)).** Terms end with
chance `τ = 1/100` a round and entries are Poisson with mean `b = 1/100`. Below the threshold the count is `0, …, 6`;
from `i` it moves to `j` with chance `stay τ b i j`, and every other move captures. The mean numbers of rounds `T i`
to a capture from `i` solve the seven equations below, and `T 0` is `2.43 × 10⁵` to three figures (`2.429 × 10⁵`). -/
theorem worked_mean_time_seven (T : Fin 7 → ℝ)
    (hT : ∀ i : Fin 7, T i = 1 + ∑ j : Fin 7, stay (1 / 100) (1 / 100) i j * T j) :
    242500 ≤ T 0 ∧ T 0 < 243500 := by
  sorry

/-- (helper) A supersolution of the mean times at `τ = 1/100`, `b = 1/1000`: the exact rational solution with `e^{−b}`
replaced by an upper bound, raised by a relative `10⁻⁵` and rounded up to six decimals. -/
def supMil : Fin 7 → ℝ :=
  ![833379855175.727728, 833379854180.726154, 833379843235.708832, 833379623340.360834, 833373025484.840890,
    833109110286.614999, 819918010421.396005]

/-- (helper) A subsolution of the mean times at `τ = 1/100`, `b = 1/1000`: the exact rational solution with `e^{−b}`
replaced by a lower bound, lowered by a relative `10⁻⁵` and rounded down to six decimals. -/
def subMil : Fin 7 → ℝ :=
  ![833363187745.298478, 833363186750.316803, 833363175805.518380, 833362955914.568245, 833356358191.004091,
    833092448271.029383, 819901612225.169500]

/-- (helper) `supMil` is a supersolution: `1 + P V ≤ V`, row by row. -/
theorem supMil_sup : ∀ i : Fin 7, 1 + ∑ j : Fin 7, stay (1 / 100) (1 / 1000) i j * supMil j ≤ supMil i := by
  sorry

/-- (helper) `subMil` is a subsolution: `U ≤ 1 + P U`, row by row. -/
theorem subMil_sub : ∀ i : Fin 7, subMil i ≤ 1 + ∑ j : Fin 7, stay (1 / 100) (1 / 1000) i j * subMil j := by
  sorry

/-- **Section 10, terms that end, worked: the mean time at `m* = 7` and `b = 1/1000` (after Proposition 10.21(b)).**
As in `worked_mean_time_seven` with entries of mean `b = 1/1000`: `T 0` is `8.33 × 10¹¹` to three figures
(`8.3337 × 10¹¹`). -/
theorem worked_mean_time_seven_permille (T : Fin 7 → ℝ)
    (hT : ∀ i : Fin 7, T i = 1 + ∑ j : Fin 7, stay (1 / 100) (1 / 1000) i j * T j) :
    832500000000 ≤ T 0 ∧ T 0 < 833500000000 := by
  sorry

end MeanTime

/-! ## D. Proposition 10.13(a): a least plan of a convex hazard has a subgradient normal to the box -/

section Subgradient

variable {ι : Type} [Fintype ι]

/-- **Proposition 10.13(a), the subgradient exists (the step the paper took from convex analysis).** Let `H` be convex
and finite on all of `ℝⁿ` and `e*` a least plan of `H` over the box `0 ≤ e ≤ D`. Then some `g` is a subgradient of
`H` at `e*` (`H e ≥ H e* + g·(e − e*)` for every `e`) with `−g` normal to the box there (`g·(e − e*) ≥ 0` on the box).
The proof separates the open convex set above the graph of `H − H e*` from the box times `(−∞, 0]` (mathlib's
`geometric_hahn_banach_open`); `H` is continuous, being convex on a finite-dimensional space. -/
theorem exists_subgrad_normal (H : (ι → ℝ) → ℝ) (hH : ConvexOn ℝ Set.univ H) (D es : ι → ℝ)
    (hes : ∀ p, 0 ≤ es p ∧ es p ≤ D p) (hmin : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → H es ≤ H e) :
    ∃ g : ι → ℝ, (∀ e, H es + ∑ p, g p * (e p - es p) ≤ H e) ∧
      ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → 0 ≤ ∑ p, g p * (e p - es p) := by
  sorry

/-- **Proposition 10.13(a), the bound with the subgradient that exists.** For `H` convex on `ℝⁿ` and `e*` a least plan
of `H` over the box `0 ≤ e ≤ D`, some subgradient `g` at `e*` with `−g` normal to the box gives, for floors `f`, every
plan `f ≤ e ≤ D` the bound `H(e) − H(e*) ≥ Σ_{p: g_p > 0} g_p f_p` (`exists_subgrad_normal` with
`Veil.Frontier.floor_price_subgradient`). -/
theorem floor_price_convex (H : (ι → ℝ) → ℝ) (hH : ConvexOn ℝ Set.univ H) (D f es : ι → ℝ)
    (hes : ∀ p, 0 ≤ es p ∧ es p ≤ D p) (hmin : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → H es ≤ H e) :
    ∃ g : ι → ℝ, (∀ e, H es + ∑ p, g p * (e p - es p) ≤ H e) ∧
      (∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → 0 ≤ ∑ p, g p * (e p - es p)) ∧
      ∀ e : ι → ℝ, (∀ p, f p ≤ e p ∧ e p ≤ D p) → ∑ p, max (g p) 0 * f p ≤ H e - H es := by
  sorry

end Subgradient

end

end Veil.Review9
