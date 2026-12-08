/-
veil: W24, what the paper left to citation or to exact computation (Sections 10 and 11, the closing remarks on what
the Lean checks). PROOFS, 6 December 2026.
The statements are those of statements/Review9_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
Part A: a law of the infinite paths exists for every process (`Veil.LedgerForever.IsPathLaw`), which the paper cited
(the Ionescu-Tulcea theorem): the path is drawn round by round from independent uniform numbers, on mathlib's product
of countably many probability measures (`MeasureTheory.Measure.infinitePi`, which mathlib builds by the Ionescu-Tulcea
theorem); the bounds of `Veil.LedgerForever` on the paths then hold on a measure that exists. Part B: Section 10's
worked round at the allotment `9 × 10⁻⁵`, the cap rule at its best allotment and the floor of serving all. Part C:
after Proposition 10.21(b), the mean times to a capture at `m* = 7`, between a subsolution and a supersolution of the
chain's equations. Part D: Proposition 10.13(a), the subgradient with `−g` normal to the box exists for a convex
hazard (separation, mathlib's `geometric_hahn_banach_open`).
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
  unfold wt
  split_ifs
  · exact P.nonneg _ _
  · exact le_rfl

/-- (helper) The weight at the place of `x` is the chance of `x`. -/
theorem wt_self (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (x : α) :
    wt P e h (e x) = P.law h x := by
  unfold wt
  rw [dif_pos (e x).isLt]
  simp

/-- (helper) The weights add up to one. -/
theorem wt_sum (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) :
    ∑ i ∈ Finset.range (Fintype.card α), wt P e h i = 1 := by
  rw [Finset.sum_range (fun i => wt P e h i)]
  have hw : ∀ i : Fin (Fintype.card α), wt P e h i = P.law h (e.symm i) := by
    intro i
    unfold wt
    rw [dif_pos i.isLt]
  rw [Finset.sum_congr rfl fun i _ => hw i, Equiv.sum_comp e.symm (fun x => P.law h x)]
  exact P.total h

/-- (helper) The partial sums of the weights do not fall. -/
theorem psum_mono (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) {j k : ℕ} (hjk : j ≤ k) :
    ∑ i ∈ Finset.range j, wt P e h i ≤ ∑ i ∈ Finset.range k, wt P e h i := by
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hjk))
    (fun i _ _ => wt_nonneg P e h i)

/-- (helper) The right end of the cell of `x` is the partial sum through `x`. -/
theorem lo_add (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (x : α) :
    lo P e h x + P.law h x = ∑ i ∈ Finset.range ((e x : ℕ) + 1), wt P e h i := by
  rw [Finset.sum_range_succ, wt_self]
  rfl

/-- (helper) Each cell lies in `[0, 1)`. -/
theorem cell_subset (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (x : α) :
    cell P e h x ⊆ Set.Ico 0 1 := by
  intro u hu
  have h0 : 0 ≤ lo P e h x := Finset.sum_nonneg fun i _ => wt_nonneg P e h i
  have h1 : lo P e h x + P.law h x ≤ 1 := by
    rw [lo_add, ← wt_sum P e h]
    exact psum_mono P e h (by have := (e x).isLt; omega)
  exact ⟨le_trans h0 hu.1, lt_of_lt_of_le hu.2 h1⟩

/-- (helper) No number lies in two cells. -/
theorem cell_unique (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) {u : ℝ} {x y : α}
    (hx : u ∈ cell P e h x) (hy : u ∈ cell P e h y) : x = y := by
  by_contra hxy
  have hne : (e x : ℕ) ≠ e y := fun h' => hxy (e.injective (Fin.ext h'))
  have ex : lo P e h x = ∑ i ∈ Finset.range (e x), wt P e h i := rfl
  have ey : lo P e h y = ∑ i ∈ Finset.range (e y), wt P e h i := rfl
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hm := psum_mono P e h (show (e x : ℕ) + 1 ≤ e y by omega)
    rw [← lo_add] at hm
    have := hx.2
    have := hy.1
    linarith
  · have hm := psum_mono P e h (show (e y : ℕ) + 1 ≤ e x by omega)
    rw [← lo_add] at hm
    have := hy.2
    have := hx.1
    linarith

/-- (helper) Every number of `[0, 1)` lies in some cell. -/
theorem cell_cover (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    ∃ x, u ∈ cell P e h x := by
  classical
  have hn : 0 < Fintype.card α := by
    by_contra h0
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp (by omega)
    have := P.total h
    simp at this
  have hlast : u < ∑ i ∈ Finset.range (Fintype.card α - 1 + 1), wt P e h i := by
    rw [Nat.sub_add_cancel hn, wt_sum]
    exact hu1
  have hex : ∃ j, u < ∑ i ∈ Finset.range (j + 1), wt P e h i := ⟨_, hlast⟩
  have hj : u < ∑ i ∈ Finset.range (Nat.find hex + 1), wt P e h i := Nat.find_spec hex
  have hjn : Nat.find hex < Fintype.card α := by
    have := Nat.find_min' hex hlast
    omega
  have hlo : ∑ i ∈ Finset.range (Nat.find hex), wt P e h i ≤ u := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      simpa using hu0
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      rw [Nat.sub_add_cancel hpos] at this
      exact not_lt.mp this
  refine ⟨e.symm ⟨Nat.find hex, hjn⟩, ?_, ?_⟩
  · show ∑ i ∈ Finset.range (e (e.symm ⟨Nat.find hex, hjn⟩)), wt P e h i ≤ u
    simpa using hlo
  · rw [lo_add]
    simpa using hj

open Classical in
/-- (helper) The outcome drawn after `h` from the number `u`: the outcome whose cell holds `u`, and `x₀` when no cell
holds it (outside `[0, 1)`). -/
def sample (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α) (h : List α) (u : ℝ) : α :=
  if hx : ∃ x, u ∈ cell P e h x then hx.choose else x₀

/-- (helper) On `[0, 1)` the outcome drawn is `x` exactly when `u` lies in the cell of `x`. -/
theorem sample_eq_iff (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α) (h : List α) {u : ℝ} (hu0 : 0 ≤ u)
    (hu1 : u < 1) (x : α) : sample P e x₀ h u = x ↔ u ∈ cell P e h x := by
  have hex := cell_cover P e h hu0 hu1
  unfold sample
  rw [dif_pos hex]
  constructor
  · rintro rfl
    exact hex.choose_spec
  · intro hx
    exact cell_unique P e h hex.choose_spec hx

/-- (helper) A cell is measurable. -/
theorem measurableSet_cell (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (x : α) :
    MeasurableSet (cell P e h x) := by
  unfold cell
  exact measurableSet_Ico

/-- (helper) The draw is measurable in `u`. -/
theorem measurableSet_sample [MeasurableSpace α] (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α)
    (h : List α) (x : α) : MeasurableSet (sample P e x₀ h ⁻¹' {x}) := by
  have hs : sample P e x₀ h ⁻¹' {x} = cell P e h x ∪ ((⋃ y, cell P e h y)ᶜ ∩ {_u | x₀ = x}) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_iUnion, Set.mem_setOf_eq]
    unfold sample
    by_cases hex : ∃ y, u ∈ cell P e h y
    · rw [dif_pos hex]
      constructor
      · rintro rfl
        exact Or.inl hex.choose_spec
      · rintro (hx | ⟨hn, _⟩)
        · exact cell_unique P e h hex.choose_spec hx
        · exact absurd hex hn
    · rw [dif_neg hex]
      constructor
      · intro h0
        exact Or.inr ⟨hex, h0⟩
      · rintro (hx | ⟨_, h0⟩)
        · exact absurd ⟨x, hx⟩ hex
        · exact h0
  rw [hs]
  exact (measurableSet_cell P e h x).union
    ((MeasurableSet.iUnion fun y => measurableSet_cell P e h y).compl.inter (MeasurableSet.const _))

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
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show pathU P e x₀ U t :: LedgerForever.pathHist (pathU P e x₀ U) t = _
    rw [ih]
    rfl

/-- (helper) The events "the first `t` rounds drew `l`" are measurable. -/
theorem measurableSet_histU (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α) [MeasurableSpace α] :
    ∀ (t : ℕ) (l : List α), MeasurableSet {U : ℕ → ℝ | histU P e x₀ U t = l} := by
  intro t
  induction t with
  | zero =>
    intro l
    show MeasurableSet {_U : ℕ → ℝ | ([] : List α) = l}
    exact MeasurableSet.const _
  | succ t ih =>
    intro l
    cases l with
    | nil =>
      have : {U : ℕ → ℝ | histU P e x₀ U (t + 1) = []} = ∅ := by
        ext U
        simp [histU]
      rw [this]
      exact MeasurableSet.empty
    | cons x l =>
      have : {U : ℕ → ℝ | histU P e x₀ U (t + 1) = x :: l} =
          {U | histU P e x₀ U t = l} ∩ (fun U : ℕ → ℝ => U t) ⁻¹' (sample P e x₀ l ⁻¹' {x}) := by
        ext U
        simp only [histU, List.cons.injEq, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          subst h2
          exact ⟨rfl, h1⟩
        · rintro ⟨h2, h1⟩
          subst h2
          exact ⟨h1, rfl⟩
      rw [this]
      exact (ih l).inter (measurable_pi_apply t (measurableSet_sample P e x₀ l x))

/-- (helper) The drawn path is a measurable function of the numbers. -/
theorem measurable_pathU [MeasurableSpace α] (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α) :
    Measurable (pathU P e x₀) := by
  refine measurable_pi_iff.mpr fun t => measurable_to_countable' fun x => ?_
  have : (fun U => pathU P e x₀ U t) ⁻¹' {x} =
      ⋃ l : List α, {U : ℕ → ℝ | histU P e x₀ U t = l} ∩ (fun U : ℕ → ℝ => U t) ⁻¹' (sample P e x₀ l ⁻¹' {x}) := by
    ext U
    simp only [pathU, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_setOf_eq]
    constructor
    · intro hU
      exact ⟨_, rfl, hU⟩
    · rintro ⟨l, hl, hU⟩
      rw [hl]
      exact hU
  rw [this]
  exact MeasurableSet.iUnion fun l =>
    (measurableSet_histU P e x₀ t l).inter (measurable_pi_apply t (measurableSet_sample P e x₀ l x))

/-- (helper) The cells of the rounds of `h`: round `i < |h|` gets the cell, after the first `i` outcomes of `h`, of
its `i`-th outcome; every later round, every number. -/
def cells (P : Process α) (e : α ≃ Fin (Fintype.card α)) : List α → ℕ → Set ℝ
  | [], _ => Set.univ
  | x :: h, i => if i = h.length then cell P e h x else cells P e h i

/-- (helper) The cells of the rounds are measurable. -/
theorem measurableSet_cells (P : Process α) (e : α ≃ Fin (Fintype.card α)) :
    ∀ (h : List α) (i : ℕ), MeasurableSet (cells P e h i) := by
  intro h
  induction h with
  | nil => intro i; exact MeasurableSet.univ
  | cons x h ih =>
    intro i
    simp only [cells]
    split_ifs
    · exact measurableSet_cell P e h x
    · exact ih i

/-- (helper) With every number in `[0, 1)`, the first `|h|` rounds draw `h` exactly when each of those rounds' numbers
lies in its cell. -/
theorem histU_eq_iff (P : Process α) (e : α ≃ Fin (Fintype.card α)) (x₀ : α) (U : ℕ → ℝ)
    (hU : ∀ i, U i ∈ Set.Ico (0 : ℝ) 1) :
    ∀ h : List α, histU P e x₀ U h.length = h ↔ ∀ i < h.length, U i ∈ cells P e h i := by
  intro h
  induction h with
  | nil => simp [histU]
  | cons x h ih =>
    simp only [List.length_cons, histU, List.cons.injEq, cells]
    constructor
    · rintro ⟨h1, h2⟩
      have hh := ih.mp h2
      rw [h2, sample_eq_iff P e x₀ h (hU _).1 (hU _).2] at h1
      intro i hi
      by_cases hil : i = h.length
      · rw [if_pos hil]
        rw [hil]
        exact h1
      · rw [if_neg hil]
        exact hh i (by omega)
    · intro hall
      have h2 : histU P e x₀ U h.length = h := by
        refine ih.mpr fun i hi => ?_
        have := hall i (by omega)
        rwa [if_neg (by omega)] at this
      refine ⟨?_, h2⟩
      rw [h2, sample_eq_iff P e x₀ h (hU _).1 (hU _).2]
      have := hall h.length (by omega)
      rwa [if_pos rfl] at this

/-- (helper) The uniform law on `[0, 1)`. -/
def unif : Measure ℝ := volume.restrict (Set.Ico 0 1)

/-- (helper) The uniform law on `[0, 1)` is a probability measure. -/
instance unif_isProb : IsProbabilityMeasure unif :=
  ⟨by simp [unif]⟩

/-- (helper) A cell has the chance of its outcome under the uniform law. -/
theorem unif_cell (P : Process α) (e : α ≃ Fin (Fintype.card α)) (h : List α) (x : α) :
    unif (cell P e h x) = ENNReal.ofReal (P.law h x) := by
  unfold unif
  rw [Measure.restrict_apply (measurableSet_cell P e h x), Set.inter_eq_left.mpr (cell_subset P e h x)]
  unfold cell
  rw [Real.volume_Ico]
  congr 1
  ring

/-- (helper) The chance of a history is nonnegative. -/
theorem mass_nonneg (P : Process α) : ∀ h : List α, 0 ≤ Measured.mass P h := by
  intro h
  induction h with
  | nil => simp [Measured.mass]
  | cons x h ih => exact mul_nonneg ih (P.nonneg h x)

/-- (helper) The numbers of the first `|h|` rounds lie in their cells with chance the chance of `h`. -/
theorem infinitePi_cells (P : Process α) (e : α ≃ Fin (Fintype.card α)) :
    ∀ h : List α, Measure.infinitePi (fun _ : ℕ => unif) (Set.pi (↑(Finset.range h.length)) (cells P e h)) =
      ENNReal.ofReal (Measured.mass P h) := by
  intro h
  rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_cells P e h i)]
  induction h with
  | nil => simp [Measured.mass]
  | cons x h ih =>
    rw [List.length_cons, Finset.prod_range_succ]
    have hs : ∏ i ∈ Finset.range h.length, unif (cells P e (x :: h) i) =
        ∏ i ∈ Finset.range h.length, unif (cells P e h i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have : i ≠ h.length := by
        have := Finset.mem_range.mp hi
        omega
      simp only [cells, if_neg this]
    have hc : cells P e (x :: h) h.length = cell P e h x := by
      simp [cells]
    rw [hs, ih, hc, unif_cell, Measured.mass, ENNReal.ofReal_mul (mass_nonneg P h)]

/-- (helper) Every number lies in `[0, 1)` with chance one. -/
theorem infinitePi_Ico_compl :
    Measure.infinitePi (fun _ : ℕ => unif) {U : ℕ → ℝ | ∀ i, U i ∈ Set.Ico (0 : ℝ) 1}ᶜ = 0 := by
  have hs : {U : ℕ → ℝ | ∀ i, U i ∈ Set.Ico (0 : ℝ) 1}ᶜ =
      ⋃ i, Set.pi (↑({i} : Finset ℕ)) (fun _ => (Set.Ico (0 : ℝ) 1)ᶜ) := by
    ext U
    simp
  rw [hs]
  refine measure_iUnion_null fun i => ?_
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Ico.compl)]
  simp only [Finset.prod_singleton]
  unfold unif
  rw [Measure.restrict_apply measurableSet_Ico.compl]
  simp

/-- **A law of the paths exists for every process (the Ionescu-Tulcea theorem, as `Veil.LedgerForever` cites it).**
For every process `P` on a finite set of round outcomes there is a probability measure on the infinite paths whose
finite-dimensional laws are those of `P`: the chance that a path begins with the history `h` is the chance of `h` under
`P`. It is the law of the path drawn round by round, each outcome from an independent uniform number in `[0, 1)` cut
into intervals of lengths the chances given the history so far. -/
theorem pathLaw_exists [MeasurableSpace α] [MeasurableSingletonClass α] (P : Process α) :
    ∃ μ : Measure (ℕ → α), IsProbabilityMeasure μ ∧ LedgerForever.IsPathLaw P μ := by
  have hne : Nonempty α := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := P.total []
    simp at this
  obtain ⟨x₀⟩ := hne
  set e := Fintype.equivFin α
  set ν := Measure.infinitePi (fun _ : ℕ => unif)
  have hpath : LedgerForever.IsPathLaw P (ν.map (pathU P e x₀)) := by
    intro h
    rw [Measure.map_apply (measurable_pathU P e x₀) (LedgerForever.measurableSet_hist h.length (fun l => l = h))]
    have hpre : pathU P e x₀ ⁻¹' {ω | LedgerForever.pathHist ω h.length = h} =
        {U : ℕ → ℝ | histU P e x₀ U h.length = h} := by
      ext U
      simp only [Set.mem_preimage, Set.mem_setOf_eq, pathHist_pathU]
    have hG : ∀ s : Set (ℕ → ℝ), ν (s ∩ {U : ℕ → ℝ | ∀ i, U i ∈ Set.Ico (0 : ℝ) 1}) = ν s :=
      fun s => measure_inter_conull infinitePi_Ico_compl
    have hset : {U : ℕ → ℝ | histU P e x₀ U h.length = h} ∩ {U : ℕ → ℝ | ∀ i, U i ∈ Set.Ico (0 : ℝ) 1} =
        Set.pi (↑(Finset.range h.length)) (cells P e h) ∩ {U : ℕ → ℝ | ∀ i, U i ∈ Set.Ico (0 : ℝ) 1} := by
      ext U
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(histU_eq_iff P e x₀ U h2 h).mp h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(histU_eq_iff P e x₀ U h2 h).mpr h1, h2⟩
    rw [hpre, ← hG, hset, hG, infinitePi_cells]
  exact ⟨_, LedgerForever.isProbabilityMeasure_of_isPathLaw P _ hpath, hpath⟩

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
  obtain ⟨μ, hμ1, hμ⟩ := pathLaw_exists P
  exact ⟨μ, hμ1, hμ, (LedgerForever.ledger_paths P μ hμ harm G L₀ _ a hcover hspend hG le_rfl).1⟩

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
  unfold totalHazard hazard
  rw [b_top_const θ, b_sum_split _ (1 / 10 ^ 7 * θ) (1 / 10 ^ 5 * θ) (fun p => by unfold recB; split_ifs <;> simp [*]),
    b_sum_split _ (h * (1 - θ)) (h * (1 - θ)) (fun p => by split_ifs <;> simp [*])]
  ring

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
  refine ⟨by rw [hc]; norm_num, cap_total c _ _, ?_⟩
  rw [cap_total, hc, abs_le]
  constructor <;> norm_num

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
  refine ⟨fun θ h0 h1 => ?_, fun θ h0 h1 => ?_, ?_⟩
  · rw [cap_total, cap_total, hc]
    nlinarith
  · rw [cap_total, cap_total, hc]
    nlinarith
  · rw [cap_total]
    norm_num

/-- **No number of authorizers takes the allotment of serving all below `mγs + U` (Section 10, worked example;
`examples/installation.py`).** With `γ = 1/1000`, `m = 6`, `s = 1/100`, `ρ_A = 77/500` and `U = 90·10⁻⁷ + 10·10⁻⁵`, the
inside hazard of serving all at `k` authorizers is `6γῑ_k + U` with `ῑ_k = s + (1 − s)ρ_A^k`; for every `k` it is at
least `6γs + U = 1.69 × 10⁻⁴`. -/
theorem serve_all_floor :
    (∀ k : ℕ, 169 / 10 ^ 6 ≤ 6 * (1 / 1000 * (1 / 100 + (1 - 1 / 100) * (77 / 500 : ℝ) ^ k)) +
      (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) ∧
      6 * (1 / 1000 * (1 / 100 : ℝ)) + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) = 169 / 10 ^ 6 := by
  constructor
  · intro k
    have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 77 / 500) k
    nlinarith
  · norm_num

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
  unfold stay
  refine Finset.sum_nonneg fun s _ => ?_
  have : 0 ≤ 1 - τ := by linarith
  positivity

/-- (helper) A maximum principle: with `P ≥ 0` and a positive `V` that `P` lowers strictly (`P V < V`), every `W`
with `W ≤ P W` is at most `0`. -/
theorem le_zero_of_le_mul {n : ℕ} (P : Fin n → Fin n → ℝ) (hP : ∀ i j, 0 ≤ P i j) (V : Fin n → ℝ)
    (hV : ∀ i, 0 < V i) (hPV : ∀ i, ∑ j, P i j * V j < V i) (W : Fin n → ℝ) (hW : ∀ i, W i ≤ ∑ j, P i j * W j) :
    ∀ i, W i ≤ 0 := by
  by_contra hc
  simp only [not_forall, not_le] at hc
  obtain ⟨i, hi⟩ := hc
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => W k / V k) ⟨i, Finset.mem_univ i⟩
  have hMpos : 0 < W k / V k := lt_of_lt_of_le (div_pos hi (hV i)) (hk i (Finset.mem_univ i))
  have hle : ∀ j, W j ≤ W k / V k * V j := fun j => by
    have := hk j (Finset.mem_univ j)
    rwa [div_le_iff₀ (hV j)] at this
  have hWk : W k / V k * V k = W k := div_mul_cancel₀ _ (hV k).ne'
  have h1 : ∑ j, P k j * W j ≤ W k / V k * ∑ j, P k j * V j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by nlinarith [hP k j, hle j]
  have h2 : W k / V k * ∑ j, P k j * V j < W k / V k * V k := mul_lt_mul_of_pos_left (hPV k) hMpos
  linarith [hW k]

/-- (helper) A solution of `T = 1 + P T` lies between a subsolution `U ≤ 1 + P U` and a positive supersolution
`V ≥ 1 + P V`. -/
theorem between {n : ℕ} (P : Fin n → Fin n → ℝ) (hP : ∀ i j, 0 ≤ P i j) (T U V : Fin n → ℝ)
    (hT : ∀ i, T i = 1 + ∑ j, P i j * T j) (hV0 : ∀ i, 0 < V i) (hV : ∀ i, 1 + ∑ j, P i j * V j ≤ V i)
    (hU : ∀ i, U i ≤ 1 + ∑ j, P i j * U j) : ∀ i, U i ≤ T i ∧ T i ≤ V i := by
  have hPV : ∀ i, ∑ j, P i j * V j < V i := fun i => by linarith [hV i]
  have up := le_zero_of_le_mul P hP V hV0 hPV (fun i => T i - V i) (fun i => by
    have e : ∑ j, P i j * (T j - V j) = ∑ j, P i j * T j - ∑ j, P i j * V j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    linarith [hT i, hV i])
  have down := le_zero_of_le_mul P hP V hV0 hPV (fun i => U i - T i) (fun i => by
    have e : ∑ j, P i j * (U j - T j) = ∑ j, P i j * U j - ∑ j, P i j * T j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    linarith [hT i, hU i])
  exact fun i => ⟨by linarith [down i], by linarith [up i]⟩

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
  have hE := Real.exp_bound (x := -(1 / 100 : ℝ)) (by norm_num [abs_le]) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at hE
  obtain ⟨hlo, hhi⟩ := hE
  intro i
  fin_cases i <;>
  · norm_num [stay, supTen, Fin.sum_univ_succ]
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose, Nat.factorial]
    linarith

/-- (helper) `subTen` is a subsolution: `U ≤ 1 + P U`, row by row. -/
theorem subTen_sub : ∀ i : Fin 7, subTen i ≤ 1 + ∑ j : Fin 7, stay (1 / 100) (1 / 100) i j * subTen j := by
  have hE := Real.exp_bound (x := -(1 / 100 : ℝ)) (by norm_num [abs_le]) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at hE
  obtain ⟨hlo, hhi⟩ := hE
  intro i
  fin_cases i <;>
  · norm_num [stay, subTen, Fin.sum_univ_succ]
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose, Nat.factorial]
    linarith

/-- **Section 10, terms that end, worked: the mean time at `m* = 7` (after Proposition 10.21(b)).** Terms end with
chance `τ = 1/100` a round and entries are Poisson with mean `b = 1/100`. Below the threshold the count is `0, …, 6`;
from `i` it moves to `j` with chance `stay τ b i j`, and every other move captures. The mean numbers of rounds `T i`
to a capture from `i` solve the seven equations below, and `T 0` is `2.43 × 10⁵` to three figures (`2.429 × 10⁵`). -/
theorem worked_mean_time_seven (T : Fin 7 → ℝ)
    (hT : ∀ i : Fin 7, T i = 1 + ∑ j : Fin 7, stay (1 / 100) (1 / 100) i j * T j) :
    242500 ≤ T 0 ∧ T 0 < 243500 := by
  have hV0 : ∀ i : Fin 7, 0 < supTen i := by
    intro i
    fin_cases i <;> norm_num [supTen]
  obtain ⟨h1, h2⟩ := between (fun i j : Fin 7 => stay (1 / 100) (1 / 100) i j)
    (fun i j => stay_nonneg _ _ (by norm_num) (by norm_num) (by norm_num) _ _) T subTen supTen hT hV0 supTen_sup
    subTen_sub 0
  norm_num [supTen, subTen] at h1 h2
  constructor <;> linarith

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
  have hE := Real.exp_bound (x := -(1 / 1000 : ℝ)) (by norm_num [abs_le]) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at hE
  obtain ⟨hlo, hhi⟩ := hE
  intro i
  fin_cases i <;>
  · norm_num [stay, supMil, Fin.sum_univ_succ]
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose, Nat.factorial]
    linarith

/-- (helper) `subMil` is a subsolution: `U ≤ 1 + P U`, row by row. -/
theorem subMil_sub : ∀ i : Fin 7, subMil i ≤ 1 + ∑ j : Fin 7, stay (1 / 100) (1 / 1000) i j * subMil j := by
  have hE := Real.exp_bound (x := -(1 / 1000 : ℝ)) (by norm_num [abs_le]) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial, abs_le] at hE
  obtain ⟨hlo, hhi⟩ := hE
  intro i
  fin_cases i <;>
  · norm_num [stay, subMil, Fin.sum_univ_succ]
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose, Nat.factorial]
    linarith

/-- **Section 10, terms that end, worked: the mean time at `m* = 7` and `b = 1/1000` (after Proposition 10.21(b)).**
As in `worked_mean_time_seven` with entries of mean `b = 1/1000`: `T 0` is `8.33 × 10¹¹` to three figures
(`8.3337 × 10¹¹`). -/
theorem worked_mean_time_seven_permille (T : Fin 7 → ℝ)
    (hT : ∀ i : Fin 7, T i = 1 + ∑ j : Fin 7, stay (1 / 100) (1 / 1000) i j * T j) :
    832500000000 ≤ T 0 ∧ T 0 < 833500000000 := by
  have hV0 : ∀ i : Fin 7, 0 < supMil i := by
    intro i
    fin_cases i <;> norm_num [supMil]
  obtain ⟨h1, h2⟩ := between (fun i j : Fin 7 => stay (1 / 100) (1 / 1000) i j)
    (fun i j => stay_nonneg _ _ (by norm_num) (by norm_num) (by norm_num) _ _) T subMil supMil hT hV0 supMil_sup
    subMil_sub 0
  norm_num [supMil, subMil] at h1 h2
  constructor <;> linarith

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
  classical
  have hc : Continuous H := continuousOn_univ.mp (hH.continuousOn isOpen_univ)
  have hAo : IsOpen {z : (ι → ℝ) × ℝ | H z.1 - H es < z.2} :=
    isOpen_lt ((hc.comp continuous_fst).sub continuous_const) continuous_snd
  have hAc : Convex ℝ {z : (ι → ℝ) × ℝ | H z.1 - H es < z.2} := by
    intro z1 hz1 z2 hz2 a b ha hb hab
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hz1 hz2 ⊢
    have hconv := hH.2 (Set.mem_univ z1.1) (Set.mem_univ z2.1) ha hb hab
    simp only [smul_eq_mul] at hconv
    rcases ha.eq_or_lt with ha0 | hapos
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hz2
    · have h1 := mul_lt_mul_of_pos_left hz1 hapos
      have h2 := mul_le_mul_of_nonneg_left hz2.le hb
      rw [mul_sub] at h1 h2
      have e : H es = a * H es + b * H es := by rw [← add_mul, hab, one_mul]
      linarith
  have hCc : Convex ℝ {z : (ι → ℝ) × ℝ | (∀ p, 0 ≤ z.1 p ∧ z.1 p ≤ D p) ∧ z.2 ≤ 0} := by
    intro z1 hz1 z2 hz2 a b ha hb hab
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply] at hz1 hz2 ⊢
    refine ⟨fun p => ⟨?_, ?_⟩, ?_⟩
    · have h1 := mul_nonneg ha (hz1.1 p).1
      have h2 := mul_nonneg hb (hz2.1 p).1
      try simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · have h1 := mul_le_mul_of_nonneg_left (hz1.1 p).2 ha
      have h2 := mul_le_mul_of_nonneg_left (hz2.1 p).2 hb
      have e : D p = a * D p + b * D p := by rw [← add_mul, hab, one_mul]
      try simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hz1.2 ha
      have h2 := mul_le_mul_of_nonneg_left hz2.2 hb
      rw [mul_zero] at h1 h2
      linarith
  have hdisj : Disjoint {z : (ι → ℝ) × ℝ | H z.1 - H es < z.2}
      {z : (ι → ℝ) × ℝ | (∀ p, 0 ≤ z.1 p ∧ z.1 p ≤ D p) ∧ z.2 ≤ 0} := by
    rw [Set.disjoint_left]
    rintro z hzA ⟨hzB, hz0⟩
    have := hmin z.1 hzB
    simp only [Set.mem_setOf_eq] at hzA
    linarith
  obtain ⟨φ, u, hφA, hφC⟩ := geometric_hahn_banach_open hAc hAo hCc hdisj
  have hsplit : ∀ (x : ι → ℝ) (t : ℝ), φ (x, t) = φ (x, 0) + t * φ (0, 1) := by
    intro x t
    have : ((x, t) : (ι → ℝ) × ℝ) = (x, 0) + t • ((0 : ι → ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  have hu1 : u ≤ φ (es, 0) := hφC (es, 0) ⟨hes, le_rfl⟩
  have hA : ∀ x : ι → ℝ, ∀ ε > 0, φ (x, 0) + (H x - H es + ε) * φ (0, 1) < u := by
    intro x ε hε
    rw [← hsplit]
    exact hφA _ (by simp only [Set.mem_setOf_eq]; linarith)
  have hβ : φ (0, 1) < 0 := by
    have := hA es 1 one_pos
    simp only [sub_self, zero_add, one_mul] at this
    linarith
  have hu2 : φ (es, 0) ≤ u := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := hA es (ε / -φ (0, 1)) (div_pos hε (neg_pos.mpr hβ))
    have e0 : ε / -φ (0, 1) * φ (0, 1) = -ε := by
      field_simp [hβ.ne]
    have e1 : (H es - H es + ε / -φ (0, 1)) * φ (0, 1) = -ε := by
      rw [add_mul, e0]
      ring
    rw [e1] at this
    linarith
  have hsub : ∀ x : ι → ℝ, φ (x, 0) + (H x - H es) * φ (0, 1) ≤ φ (es, 0) := by
    intro x
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have := hA x (ε / -φ (0, 1)) (div_pos hε (neg_pos.mpr hβ))
    have e0 : ε / -φ (0, 1) * φ (0, 1) = -ε := by
      field_simp [hβ.ne]
    have e1 : (H x - H es + ε / -φ (0, 1)) * φ (0, 1) = (H x - H es) * φ (0, 1) - ε := by
      rw [add_mul, e0]
      ring
    rw [e1] at this
    linarith
  have hlin : ∀ y : ι → ℝ, φ (y, 0) = ∑ p, y p * φ (Pi.single p 1, 0) := by
    intro y
    have : ((y, 0) : (ι → ℝ) × ℝ) = ∑ p, y p • ((Pi.single p 1 : ι → ℝ), (0 : ℝ)) := by
      ext q
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [this, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_smul, smul_eq_mul]
  have hdiff : ∀ x : ι → ℝ, ∑ p, φ (Pi.single p 1, 0) / -φ (0, 1) * (x p - es p) =
      (φ (x, 0) - φ (es, 0)) / -φ (0, 1) := by
    intro x
    rw [hlin x, hlin es, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun p _ => by ring
  refine ⟨fun p => φ (Pi.single p 1, 0) / -φ (0, 1), fun x => ?_, fun x hx => ?_⟩
  · rw [hdiff x]
    have hb : 0 < -φ (0, 1) := neg_pos.mpr hβ
    have := hsub x
    have : (φ (x, 0) - φ (es, 0)) / -φ (0, 1) ≤ H x - H es := by
      rw [div_le_iff₀ hb]
      nlinarith
    linarith
  · rw [hdiff x]
    have := hφC (x, 0) ⟨hx, le_rfl⟩
    exact div_nonneg (by linarith) (neg_pos.mpr hβ).le

/-- **Proposition 10.13(a), the bound with the subgradient that exists.** For `H` convex on `ℝⁿ` and `e*` a least plan
of `H` over the box `0 ≤ e ≤ D`, some subgradient `g` at `e*` with `−g` normal to the box gives, for floors `f`, every
plan `f ≤ e ≤ D` the bound `H(e) − H(e*) ≥ Σ_{p: g_p > 0} g_p f_p` (`exists_subgrad_normal` with
`Veil.Frontier.floor_price_subgradient`). -/
theorem floor_price_convex (H : (ι → ℝ) → ℝ) (hH : ConvexOn ℝ Set.univ H) (D f es : ι → ℝ)
    (hes : ∀ p, 0 ≤ es p ∧ es p ≤ D p) (hmin : ∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → H es ≤ H e) :
    ∃ g : ι → ℝ, (∀ e, H es + ∑ p, g p * (e p - es p) ≤ H e) ∧
      (∀ e : ι → ℝ, (∀ p, 0 ≤ e p ∧ e p ≤ D p) → 0 ≤ ∑ p, g p * (e p - es p)) ∧
      ∀ e : ι → ℝ, (∀ p, f p ≤ e p ∧ e p ≤ D p) → ∑ p, max (g p) 0 * f p ≤ H e - H es := by
  obtain ⟨g, hsub, hopt⟩ := exists_subgrad_normal H hH D es hes hmin
  exact ⟨g, hsub, hopt, fun e he => Veil.Frontier.floor_price_subgradient H D f es g hes hsub hopt e he⟩

end Subgradient

end

end Veil.Review9
