/-
veil: the remaining statements of Propositions 10.17 and 11.4 and of Section S4, and Proposition 11.7 in its sharp
form (Proposition 11.4(d)-(f) with the worked rectangle, the start and the gap; Proposition 11.7, parts 1 and 2;
Proposition 10.17(3) with divisible exposure and (4); the renewal plans of Appendix B, round 5; the optimum of the
checked instance of Section S4). PROOFS, 5 December 2026.
The definitions and statements are those of statements/Final_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry` and leaving the helper lemmas out. The proofs are checked here: the word-for-word check, a build, the axiom
audit and a replay.
Built on `Veil.Stock2` (W11): its weights (`coupledW`, `coupled_weights`), its bound for constant exposure
(`coupled_no_sound_gate`), its register gate (`regAdm`, `register_run_keeps_below`), its worked example
(`coupledAbarEx`, `coupledBEx`, `coupledXEx`, `coupledNEx`) and its window lemma (`window_rise_le`) are used, not
restated; `Veil.TopSum` supplies `topSum`. Large integer comparisons (the renewal plans) are decided by the kernel
(`decide +kernel`) on integer recurrences proved equal to the binomial sums.
-/

import Mathlib
import Veil.Stock
import Veil.Stock2
import Veil.TopSum

open scoped BigOperators

namespace Veil.Final

open Veil.Stock Veil.Stock2

/-! ## Proposition 11.4 (d)–(f): the vector gate, a rectangle and the start, effects that land later -/

section Coupled

open Matrix Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- (helper) A nonnegative matrix is monotone on vectors. -/
theorem mv_mono (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) (u v : ι → ℝ) (h : ∀ i, u i ≤ v i) :
    ∀ i, (M *ᵥ u) i ≤ (M *ᵥ v) i := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hM i j)

omit [DecidableEq ι] in
/-- (helper) A nonnegative matrix keeps a vector nonnegative. -/
theorem mv_nonneg (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) (v : ι → ℝ) (h : ∀ i, 0 ≤ v i) :
    ∀ i, 0 ≤ (M *ᵥ v) i := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) (h j)

/-- (helper) The powers of a nonnegative matrix are nonnegative. -/
theorem pow_entries_nonneg (M : Matrix ι ι ℝ) (hM : ∀ i j, 0 ≤ M i j) : ∀ k i j, 0 ≤ (M ^ k) i j := by
  intro k
  induction k with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hM l j)

/-- (helper) One step of an orbit with a constant input: `Ā (Ā^k x + Σ_{j<k} Ā^j v) + v = Ā^(k+1) x + Σ_{j<k+1} Ā^j v`. -/
theorem orbit_step (Abar : Matrix ι ι ℝ) (x v : ι → ℝ) (k : ℕ) :
    Abar *ᵥ (Abar ^ k *ᵥ x + ∑ j ∈ Finset.range k, Abar ^ j *ᵥ v) + v =
      Abar ^ (k + 1) *ᵥ x + ∑ j ∈ Finset.range (k + 1), Abar ^ j *ᵥ v := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum, Finset.sum_range_succ']
  simp only [Matrix.mulVec_mulVec, ← pow_succ', pow_zero, Matrix.one_mulVec]
  abel

/-- The check of the vector gate of Proposition 11.4(d): the orbit of `v` under the upper matrix `Abar` stays below
the thresholds, `Abar^k v ≤ xstar` for every `k ≥ 0`. -/
def coupledSafe (Abar : Matrix ι ι ℝ) (xstar v : ι → ℝ) : Prop := ∀ k i, (Abar ^ k *ᵥ v) i ≤ xstar i

open Classical in
/-- **The vector gate of Proposition 11.4(d), its upper stock.** From `X̄ 0 = Xb0`, round `t` (from `t` to `t + 1`)
admits the request `req t` when the state it leads to, `Abar X̄ t + req t · bbar`, passes the check `coupledSafe`,
and nothing otherwise; then `X̄ (t + 1) = Abar X̄ t + (what it admits) · bbar`. -/
noncomputable def vectorGateX (Abar : Matrix ι ι ℝ) (bbar xstar Xb0 : ι → ℝ) (req : ℕ → ℝ) : ℕ → ι → ℝ
  | 0 => Xb0
  | t + 1 =>
    if coupledSafe Abar xstar (Abar *ᵥ vectorGateX Abar bbar xstar Xb0 req t + req t • bbar) then
      Abar *ᵥ vectorGateX Abar bbar xstar Xb0 req t + req t • bbar
    else Abar *ᵥ vectorGateX Abar bbar xstar Xb0 req t

open Classical in
/-- What the vector gate of Proposition 11.4(d) admits in round `t`. -/
noncomputable def vectorGateAdm (Abar : Matrix ι ι ℝ) (bbar xstar Xb0 : ι → ℝ) (req : ℕ → ℝ) (t : ℕ) : ℝ :=
  if coupledSafe Abar xstar (Abar *ᵥ vectorGateX Abar bbar xstar Xb0 req t + req t • bbar) then req t else 0

/-- (helper) The vector gate's upper stock follows `X̄ (t + 1) = Abar X̄ t + (what it admits) · bbar`. -/
theorem vectorGateX_succ (Abar : Matrix ι ι ℝ) (bbar xstar Xb0 : ι → ℝ) (req : ℕ → ℝ) (t : ℕ) :
    vectorGateX Abar bbar xstar Xb0 req (t + 1) =
      Abar *ᵥ vectorGateX Abar bbar xstar Xb0 req t + vectorGateAdm Abar bbar xstar Xb0 req t • bbar := by
  simp only [vectorGateX, vectorGateAdm]
  split_ifs <;> simp

/-- (helper) A state whose orbit stays below the thresholds keeps that property one step along its orbit. -/
theorem coupledSafe_step (Abar : Matrix ι ι ℝ) (xstar v : ι → ℝ) (h : coupledSafe Abar xstar v) :
    coupledSafe Abar xstar (Abar *ᵥ v) := by
  intro k i
  rw [Matrix.mulVec_mulVec, ← pow_succ]
  exact h (k + 1) i

/-- **The vector gate keeps every stock below its upper stock and that below the thresholds (Proposition 11.4(d)).**
Let the stocks follow `X (t + 1) i = Σ_j A t i j X t j + e t · b t i` with `0 ≤ A t ≤ Abar` and `0 ≤ b t ≤ bbar`
entrywise, where `e t` is what the vector gate admits from nonnegative requests, run from `X̄ 0 = Xb0` with
`0 ≤ X 0 ≤ Xb0`, and let the start's own orbit stay below the thresholds: `Abar^k Xb0 ≤ xstar` for every `k ≥ 0`.
Then on every path, in every round and for every stock, `0 ≤ X t i ≤ X̄ t i ≤ xstar i`. No inverse of `1 − Abar` is
needed for this part. -/
theorem coupled_vector_gate_keeps_below (A : ℕ → Matrix ι ι ℝ) (Abar : Matrix ι ι ℝ) (b : ℕ → ι → ℝ)
    (bbar xstar Xb0 : ι → ℝ) (req : ℕ → ℝ) (X : ℕ → ι → ℝ)
    (hA : ∀ t i j, 0 ≤ A t i j ∧ A t i j ≤ Abar i j) (hb : ∀ t i, 0 ≤ b t i ∧ b t i ≤ bbar i)
    (hreq : ∀ t, 0 ≤ req t) (hX0 : ∀ i, 0 ≤ X 0 i ∧ X 0 i ≤ Xb0 i)
    (hstart : ∀ k i, (Abar ^ k *ᵥ Xb0) i ≤ xstar i)
    (hX : ∀ t i, X (t + 1) i = ∑ j, A t i j * X t j + vectorGateAdm Abar bbar xstar Xb0 req t * b t i) :
    ∀ t i, 0 ≤ X t i ∧ X t i ≤ vectorGateX Abar bbar xstar Xb0 req t i ∧
      vectorGateX Abar bbar xstar Xb0 req t i ≤ xstar i := by
  classical
  have hAbar : ∀ i j, 0 ≤ Abar i j := fun i j => le_trans (hA 0 i j).1 (hA 0 i j).2
  set Xb := vectorGateX Abar bbar xstar Xb0 req with hXb
  set adm := vectorGateAdm Abar bbar xstar Xb0 req with hadm
  have hadm0 : ∀ t, 0 ≤ adm t := fun t => by
    simp only [hadm, vectorGateAdm]; split_ifs; exacts [hreq t, le_rfl]
  have hsafe : ∀ t, coupledSafe Abar xstar (Xb t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      simp only [hXb, vectorGateX]
      split_ifs with hc
      · exact hc
      · exact coupledSafe_step Abar xstar _ ih
  have hXn : ∀ t i, 0 ≤ X t i := by
    intro t
    induction t with
    | zero => exact fun i => (hX0 i).1
    | succ t ih =>
      intro i
      rw [hX t i]
      exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hA t i j).1 (ih j))
        (mul_nonneg (hadm0 t) (hb t i).1)
  have hle : ∀ t i, X t i ≤ Xb t i := by
    intro t
    induction t with
    | zero => exact fun i => (hX0 i).2
    | succ t ih =>
      intro i
      rw [hX t i, hXb, vectorGateX_succ]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      apply add_le_add
      · exact Finset.sum_le_sum fun j _ =>
          mul_le_mul (hA t i j).2 (ih j) (hXn t j) (hAbar i j)
      · exact mul_le_mul_of_nonneg_left (hb t i).2 (hadm0 t)
  intro t i
  refine ⟨hXn t i, hle t i, ?_⟩
  have := hsafe t 0 i
  simpa using this

/-- **The check is finite (Proposition 11.4(d)).** With `N (1 − Abar) = 1`, `N, Abar ≥ 0`, weights `w' = 1'N` and a
nonnegative state `v`, the weighted orbit `w' Abar^k v` does not rise with `k`; so once
`w' Abar^k v ≤ w i · xstar i` for every `i`, no later term `Abar^k' v`, `k' ≥ k`, exceeds `xstar`. -/
theorem coupled_check_finite (Abar N : Matrix ι ι ℝ) (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j)
    (hinv : N * (1 - Abar) = 1) (v xstar : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (k : ℕ)
    (hk : ∀ i, ∑ j, coupledW N j * (Abar ^ k *ᵥ v) j ≤ coupledW N i * xstar i) :
    (∀ m, ∑ j, coupledW N j * (Abar ^ (m + 1) *ᵥ v) j ≤ ∑ j, coupledW N j * (Abar ^ m *ᵥ v) j) ∧
    ∀ k', k ≤ k' → ∀ i, (Abar ^ k' *ᵥ v) i ≤ xstar i := by
  obtain ⟨hw1, hwA, -⟩ := coupled_weights N Abar hN hA hinv 0 (fun j => by simp)
  set w := coupledW N with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => le_trans zero_le_one (hw1 i)
  have hpv : ∀ m i, 0 ≤ (Abar ^ m *ᵥ v) i := fun m => mv_nonneg _ (pow_entries_nonneg Abar hA m) v hv
  have hdec : ∀ m, ∑ j, w j * (Abar ^ (m + 1) *ᵥ v) j ≤ ∑ j, w j * (Abar ^ m *ᵥ v) j := by
    intro m
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    set x := Abar ^ m *ᵥ v
    have h2 : ∑ i, w i * (Abar *ᵥ x) i = ∑ j, (∑ i, w i * Abar i j) * x j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
    exact Finset.sum_le_sum fun j _ => by rw [hwA j]; nlinarith [hpv m j]
  have hmono : ∀ n, ∑ j, w j * (Abar ^ (k + n) *ᵥ v) j ≤ ∑ j, w j * (Abar ^ k *ᵥ v) j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact le_trans (hdec (k + n)) ih
  refine ⟨hdec, fun k' hk' i => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk'
  have h1 : w i * (Abar ^ (k + n) *ᵥ v) i ≤ ∑ j, w j * (Abar ^ (k + n) *ᵥ v) j :=
    Finset.single_le_sum (f := fun j => w j * (Abar ^ (k + n) *ᵥ v) j)
      (fun j _ => mul_nonneg (hw0 j) (hpv _ j)) (Finset.mem_univ i)
  have h2 := le_trans h1 (le_trans (hmono n) (hk i))
  have hwi : 0 < w i := lt_of_lt_of_le zero_lt_one (hw1 i)
  exact le_of_mul_le_mul_left h2 hwi

/-! ### Proposition 11.4(e): a rectangle, and the start -/

/-- The worst path of Proposition 11.4(e): from the start bound `u`, with the rates at their bounds and a constant
exposure `e`, `Y t = Abar^t u + Σ_{j<t} Abar^j (e · bbar)`. -/
noncomputable def worstPath (Abar : Matrix ι ι ℝ) (bbar u : ι → ℝ) (e : ℝ) (t : ℕ) : ι → ℝ :=
  Abar ^ t *ᵥ u + ∑ j ∈ Finset.range t, Abar ^ j *ᵥ (e • bbar)

/-- (helper) The worst path starts at `u` and follows `Y (t + 1) = Abar Y t + e · bbar`. -/
theorem worstPath_succ (Abar : Matrix ι ι ℝ) (bbar u : ι → ℝ) (e : ℝ) (t : ℕ) :
    worstPath Abar bbar u e 0 = u ∧
      worstPath Abar bbar u e (t + 1) = Abar *ᵥ worstPath Abar bbar u e t + e • bbar := by
  refine ⟨by simp [worstPath], ?_⟩
  simp only [worstPath]
  rw [orbit_step]

/-- (helper) The worst path shifted: `Y (k + s) = Abar^k Y s + Σ_{j<k} Abar^j (e · bbar)`. -/
theorem worstPath_shift (Abar : Matrix ι ι ℝ) (bbar u : ι → ℝ) (e : ℝ) (s : ℕ) : ∀ k,
    worstPath Abar bbar u e (k + s) =
      Abar ^ k *ᵥ worstPath Abar bbar u e s + ∑ j ∈ Finset.range k, Abar ^ j *ᵥ (e • bbar) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + s = (k + s) + 1 by ring, (worstPath_succ Abar bbar u e (k + s)).2, ih, orbit_step]

/-- (helper) The worst path is affine in the exposure. -/
theorem worstPath_apply (Abar : Matrix ι ι ℝ) (bbar u : ι → ℝ) (e : ℝ) (t : ℕ) (i : ι) :
    worstPath Abar bbar u e t i =
      (Abar ^ t *ᵥ u) i + e * (∑ j ∈ Finset.range t, Abar ^ j *ᵥ bbar) i := by
  simp only [worstPath, Pi.add_apply, Matrix.mulVec_smul, ← Finset.smul_sum, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq ι] in
/-- **A rectangle is invariant (Proposition 11.4(e), first claim).** If `0 ≤ X 0 ≤ z` and `Abar z + e · bbar ≤ z`,
every sequence of exposures with `0 ≤ e t ≤ e` keeps `0 ≤ X t ≤ z` on every path with `0 ≤ A t ≤ Abar` and
`0 ≤ b t ≤ bbar`, with no gate. -/
theorem coupled_rectangle_invariant (A : ℕ → Matrix ι ι ℝ) (Abar : Matrix ι ι ℝ) (b : ℕ → ι → ℝ)
    (bbar z : ι → ℝ) (e : ℝ) (et : ℕ → ℝ) (X : ℕ → ι → ℝ)
    (hA : ∀ t i j, 0 ≤ A t i j ∧ A t i j ≤ Abar i j) (hb : ∀ t i, 0 ≤ b t i ∧ b t i ≤ bbar i)
    (het : ∀ t, 0 ≤ et t ∧ et t ≤ e) (hX0 : ∀ i, 0 ≤ X 0 i ∧ X 0 i ≤ z i)
    (hz : ∀ i, (Abar *ᵥ z) i + e * bbar i ≤ z i)
    (hX : ∀ t i, X (t + 1) i = ∑ j, A t i j * X t j + et t * b t i) :
    ∀ t i, 0 ≤ X t i ∧ X t i ≤ z i := by
  have hAbar : ∀ i j, 0 ≤ Abar i j := fun i j => le_trans (hA 0 i j).1 (hA 0 i j).2
  intro t
  induction t with
  | zero => exact hX0
  | succ t ih =>
    intro i
    rw [hX t i]
    refine ⟨add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hA t i j).1 (ih j).1)
      (mul_nonneg (het t).1 (hb t i).1), ?_⟩
    have h1 : ∑ j, A t i j * X t j ≤ (Abar *ᵥ z) i := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_le_sum fun j _ => mul_le_mul (hA t i j).2 (ih j).2 (ih j).1 (hAbar i j)
    have h2 : et t * b t i ≤ e * bbar i :=
      mul_le_mul (het t).2 (hb t i).2 (hb t i).1 (le_trans (het t).1 (het t).2)
    linarith [hz i]

/-- **From empty the rectangle `z = N bbar e` is exact (Proposition 11.4(e)).** With `(1 − Abar) N = 1`,
`Abar (N (e · bbar)) + e · bbar = N (e · bbar)`; and for `e ≥ 0` and nonnegative thresholds, `N (e · bbar) ≤ xstar`
exactly when `e ≤ xstar i / g i` for every stock with `g i = (N bbar) i > 0`, that is when `e ≤ e*`. -/
theorem coupled_rectangle_from_empty (Abar N : Matrix ι ι ℝ) (bbar xstar : ι → ℝ) (e : ℝ)
    (hinv : N * (1 - Abar) = 1) (hx : ∀ i, 0 ≤ xstar i) (he : 0 ≤ e) :
    Abar *ᵥ (N *ᵥ (e • bbar)) + e • bbar = N *ᵥ (e • bbar) ∧
    ((∀ i, (N *ᵥ (e • bbar)) i ≤ xstar i) ↔ ∀ i, 0 < (N *ᵥ bbar) i → e ≤ xstar i / (N *ᵥ bbar) i) := by
  have hinv' : (1 - Abar) * N = 1 := (mul_eq_one_comm_of_card_eq ι ι ℝ rfl).mp hinv
  refine ⟨?_, ?_⟩
  · have h := congrArg (fun M => M *ᵥ (e • bbar)) hinv'
    simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec] at h
    rw [sub_eq_iff_eq_add] at h
    exact (add_comm _ _).trans h.symm
  · have hg : ∀ i, (N *ᵥ (e • bbar)) i = e * (N *ᵥ bbar) i := fun i => by
      rw [Matrix.mulVec_smul]; rfl
    constructor
    · intro h i hi
      rw [le_div_iff₀ hi, ← hg]; exact h i
    · intro h i
      rw [hg]
      rcases lt_or_ge 0 ((N *ᵥ bbar) i) with hi | hi
      · have := h i hi; rw [le_div_iff₀ hi] at this; exact this
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos he hi) (hx i)

/-- **The worst path decides safety from a start (Proposition 11.4(e)).** With `Abar, bbar ≥ 0` and `e ≥ 0`, a
constant exposure `e` keeps every path from every start `0 ≤ X 0 ≤ u` below `xstar` in every round, whatever the
rates within their bounds, exactly when the worst path `Y t = Abar^t u + Σ_{j<t} Abar^j (e · bbar)` does. -/
theorem coupled_safe_from_start_iff (Abar : Matrix ι ι ℝ) (bbar u xstar : ι → ℝ) (e : ℝ)
    (hA : ∀ i j, 0 ≤ Abar i j) (hb : ∀ i, 0 ≤ bbar i) (hu : ∀ i, 0 ≤ u i) (he : 0 ≤ e) :
    (∀ (A : ℕ → Matrix ι ι ℝ) (b : ℕ → ι → ℝ) (X : ℕ → ι → ℝ),
        (∀ t i j, 0 ≤ A t i j ∧ A t i j ≤ Abar i j) → (∀ t i, 0 ≤ b t i ∧ b t i ≤ bbar i) →
        (∀ i, 0 ≤ X 0 i ∧ X 0 i ≤ u i) → (∀ t i, X (t + 1) i = ∑ j, A t i j * X t j + e * b t i) →
        ∀ t i, X t i ≤ xstar i) ↔
    ∀ t i, worstPath Abar bbar u e t i ≤ xstar i := by
  constructor
  · intro h
    refine h (fun _ => Abar) (fun _ => bbar) (worstPath Abar bbar u e) (fun _ i j => ⟨hA i j, le_rfl⟩)
      (fun _ i => ⟨hb i, le_rfl⟩) (fun i => ?_) (fun t i => ?_)
    · rw [(worstPath_succ Abar bbar u e 0).1]; exact ⟨hu i, le_rfl⟩
    · rw [(worstPath_succ Abar bbar u e t).2]; rfl
  · intro hY A b X hAb hbb hX0 hX t i
    have hle : ∀ t i, 0 ≤ X t i ∧ X t i ≤ worstPath Abar bbar u e t i := by
      intro t
      induction t with
      | zero => intro i; rw [(worstPath_succ Abar bbar u e 0).1]; exact hX0 i
      | succ t ih =>
        intro i
        rw [hX t i, (worstPath_succ Abar bbar u e t).2]
        refine ⟨add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hAb t i j).1 (ih j).1)
          (mul_nonneg he (hbb t i).1), ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        exact add_le_add (Finset.sum_le_sum fun j _ => mul_le_mul (hAb t i j).2 (ih j).2 (ih j).1 (hA i j))
          (mul_le_mul_of_nonneg_left (hbb t i).2 he)
    exact le_trans (hle t i).2 (hY t i)

/-- **The gate of (d) run from the start bound admits every rate safe from it (Proposition 11.4(e)).** With
`Abar, bbar ≥ 0` and `e ≥ 0`, if the worst path from `u` stays below `xstar`, then the start premise of (d) holds
(`Abar^k u ≤ xstar` for every `k`) and the vector gate run from `X̄ 0 = u` admits a constant request `e` in every
round, its upper stock being the worst path. -/
theorem coupled_gate_admits_rate_from_start (Abar : Matrix ι ι ℝ) (bbar u xstar : ι → ℝ) (e : ℝ)
    (hA : ∀ i j, 0 ≤ Abar i j) (hb : ∀ i, 0 ≤ bbar i) (he : 0 ≤ e)
    (hsafe : ∀ t i, worstPath Abar bbar u e t i ≤ xstar i) :
    (∀ k i, (Abar ^ k *ᵥ u) i ≤ xstar i) ∧
    ∀ t, vectorGateX Abar bbar xstar u (fun _ => e) t = worstPath Abar bbar u e t ∧
      vectorGateAdm Abar bbar xstar u (fun _ => e) t = e := by
  classical
  have hv : ∀ i, 0 ≤ (e • bbar) i := fun i => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg he (hb i)
  have hsum0 : ∀ k i, 0 ≤ (∑ j ∈ Finset.range k, Abar ^ j *ᵥ (e • bbar)) i := by
    intro k i
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => mv_nonneg _ (pow_entries_nonneg Abar hA j) _ hv i
  -- the orbit of a worst-path state stays below the worst path further on
  have horb : ∀ s, coupledSafe Abar xstar (worstPath Abar bbar u e s) := by
    intro s k i
    have h := congrFun (worstPath_shift Abar bbar u e s k) i
    rw [Pi.add_apply] at h
    linarith [hsum0 k i, hsafe (k + s) i]
  have hX : ∀ t, vectorGateX Abar bbar xstar u (fun _ => e) t = worstPath Abar bbar u e t := by
    intro t
    induction t with
    | zero => rw [(worstPath_succ Abar bbar u e 0).1]; rfl
    | succ t ih =>
      have hc : coupledSafe Abar xstar (Abar *ᵥ vectorGateX Abar bbar xstar u (fun _ => e) t + e • bbar) := by
        rw [ih, ← (worstPath_succ Abar bbar u e t).2]; exact horb (t + 1)
      simp only [vectorGateX, hc, ↓reduceIte]
      rw [ih, (worstPath_succ Abar bbar u e t).2]
  refine ⟨fun k i => ?_, fun t => ⟨hX t, ?_⟩⟩
  · have h := horb 0 k i
    rwa [(worstPath_succ Abar bbar u e 0).1] at h
  · have hc : coupledSafe Abar xstar (Abar *ᵥ vectorGateX Abar bbar xstar u (fun _ => e) t + e • bbar) := by
      rw [hX t, ← (worstPath_succ Abar bbar u e t).2]; exact horb (t + 1)
    simp only [vectorGateAdm, hc, ↓reduceIte]

/-- (helper) `N v = Σ_{j<t} Abar^j v + Abar^t (N v)` when `(1 − Abar) N = 1`. -/
theorem neumann_split (Abar N : Matrix ι ι ℝ) (hinv : N * (1 - Abar) = 1) (v : ι → ℝ) : ∀ t,
    N *ᵥ v = ∑ j ∈ Finset.range t, Abar ^ j *ᵥ v + Abar ^ t *ᵥ (N *ᵥ v) := by
  have hinv' : (1 - Abar) * N = 1 := (mul_eq_one_comm_of_card_eq ι ι ℝ rfl).mp hinv
  have h1 : N *ᵥ v = v + Abar *ᵥ (N *ᵥ v) := by
    have h := congrArg (fun M => M *ᵥ v) hinv'
    simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec] at h
    rw [sub_eq_iff_eq_add] at h
    exact h
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have h2 : Abar ^ t *ᵥ (N *ᵥ v) = Abar ^ t *ᵥ v + Abar ^ (t + 1) *ᵥ (N *ᵥ v) := by
      conv_lhs => rw [h1]
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ]
    rw [Finset.sum_range_succ, add_assoc, ← h2]
    exact ih

/-- **From empty the vector gate attains the bound of (b) (Proposition 11.4(d), last claim).** With `N (1 − Abar) = 1`,
`N, Abar, bbar ≥ 0` and `e ≥ 0`, if `N bbar e ≤ xstar` then the vector gate run from `X̄ 0 = 0` admits a constant
request `e` in every round. -/
theorem coupled_vector_gate_admits_from_empty (Abar N : Matrix ι ι ℝ) (bbar xstar : ι → ℝ) (e : ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hb : ∀ i, 0 ≤ bbar i)
    (he : 0 ≤ e) (hNe : ∀ i, (N *ᵥ (e • bbar)) i ≤ xstar i) :
    ∀ t, vectorGateAdm Abar bbar xstar 0 (fun _ => e) t = e := by
  have hv : ∀ i, 0 ≤ (e • bbar) i := fun i => by simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg he (hb i)
  have hsafe : ∀ t i, worstPath Abar bbar 0 e t i ≤ xstar i := by
    intro t i
    have h := congrFun (neumann_split Abar N hinv (e • bbar) t) i
    rw [Pi.add_apply] at h
    have h0 : 0 ≤ (Abar ^ t *ᵥ (N *ᵥ (e • bbar))) i :=
      mv_nonneg _ (pow_entries_nonneg Abar hA t) _ (mv_nonneg N hN _ hv) i
    simp only [worstPath, Matrix.mulVec_zero, zero_add]
    linarith [hNe i]
  exact fun t => ((coupled_gate_admits_rate_from_start Abar bbar 0 xstar e hA hb he hsafe).2 t).2

/-- **The largest safe exposure from a start exists, and is bounded by that of (b) (Proposition 11.4(e)).** With
`N (1 − Abar) = 1`, `N, Abar, bbar ≥ 0`, `0 < ρ` with `ρ · w j ≤ 1`, every exposure `e ≥ 0` whose worst path from `u`
stays below `xstar` has `N bbar e ≤ xstar`; and if some stock has `(N bbar) i > 0` and some `e ≥ 0` is safe from `u`,
the safe exposures have a largest element `e*(u)`. -/
theorem coupled_safe_rate_greatest [Nonempty ι] (Abar N : Matrix ι ι ℝ) (bbar u xstar : ι → ℝ) (ρ : ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) :
    (∀ e, 0 ≤ e → (∀ t i, worstPath Abar bbar u e t i ≤ xstar i) → ∀ i, (N *ᵥ (e • bbar)) i ≤ xstar i) ∧
    ∀ i, 0 < (N *ᵥ bbar) i → (∃ e, 0 ≤ e ∧ ∀ t j, worstPath Abar bbar u e t j ≤ xstar j) →
      ∃ es, IsGreatest {e : ℝ | 0 ≤ e ∧ ∀ t j, worstPath Abar bbar u e t j ≤ xstar j} es := by
  have hbound : ∀ e, 0 ≤ e → (∀ t i, worstPath Abar bbar u e t i ≤ xstar i) →
      ∀ i, (N *ᵥ (e • bbar)) i ≤ xstar i := by
    intro e _ hs i
    by_contra hlt
    rw [not_le] at hlt
    have hX : ∀ t i, worstPath Abar bbar u e (t + 1) i = ∑ j, Abar i j * worstPath Abar bbar u e t j + e * bbar i := by
      intro t i
      rw [(worstPath_succ Abar bbar u e t).2]; rfl
    have hover : xstar i < ∑ k, N i k * (e * bbar k) := hlt
    obtain ⟨t, ht⟩ := coupled_no_sound_gate Abar N bbar e ρ (worstPath Abar bbar u e) xstar i hN hA hinv hρ0 hρw hX
      hover
    exact absurd (hs t i) (not_le.mpr ht)
  refine ⟨hbound, fun i hi hne => ?_⟩
  set S := {e : ℝ | 0 ≤ e ∧ ∀ t j, worstPath Abar bbar u e t j ≤ xstar j} with hS
  have hclosed : IsClosed S := by
    have : S = Set.Ici 0 ∩ ⋂ t, ⋂ j, {e : ℝ | (Abar ^ t *ᵥ u) j + e * (∑ l ∈ Finset.range t, Abar ^ l *ᵥ bbar) j
        ≤ xstar j} := by
      ext e
      simp only [hS, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter, worstPath_apply]
    rw [this]
    refine IsClosed.inter isClosed_Ici (isClosed_iInter fun t => isClosed_iInter fun j => ?_)
    exact isClosed_le (by fun_prop) continuous_const
  have hbdd : BddAbove S := by
    refine ⟨xstar i / (N *ᵥ bbar) i, fun e he => ?_⟩
    have h := hbound e he.1 he.2 i
    rw [Matrix.mulVec_smul] at h
    rw [le_div_iff₀ hi]
    exact h
  have hne' : S.Nonempty := hne
  exact ⟨sSup S, hclosed.csSup_mem hne' hbdd, fun e he => le_csSup hbdd he⟩

/-- **A rectangle certifies only rates safe from its start (Proposition 11.4(e)).** With `Abar ≥ 0`, if `u ≤ z`,
`z ≤ xstar` and `Abar z + e · bbar ≤ z`, the worst path from `u` stays below `z`, hence below `xstar`: the rectangle's
`e` is at most `e*(u)`. -/
theorem coupled_rectangle_le_rate (Abar : Matrix ι ι ℝ) (bbar u z xstar : ι → ℝ) (e : ℝ)
    (hA : ∀ i j, 0 ≤ Abar i j) (huz : ∀ i, u i ≤ z i)
    (hzx : ∀ i, z i ≤ xstar i) (hz : ∀ i, (Abar *ᵥ z) i + e * bbar i ≤ z i) :
    ∀ t i, worstPath Abar bbar u e t i ≤ z i ∧ worstPath Abar bbar u e t i ≤ xstar i := by
  have h : ∀ t i, worstPath Abar bbar u e t i ≤ z i := by
    intro t
    induction t with
    | zero => intro i; rw [(worstPath_succ Abar bbar u e 0).1]; exact huz i
    | succ t ih =>
      intro i
      rw [(worstPath_succ Abar bbar u e t).2]
      have := mv_mono Abar hA _ _ ih i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hz i]
  exact fun t i => ⟨h t i, le_trans (h t i) (hzx i)⟩

/-- **When a rectangle certifies the whole rate (Proposition 11.4(e)).** With `N (1 − Abar) = 1` and `Abar ≥ 0`,
for `e` with `N bbar e ≤ xstar`: if `u ≤ N bbar e`, the rectangle `z = N bbar e` certifies `e` from `u` (so, at
`e = e*`, `e*(u) = e*`); and if `Abar u + e · bbar ≤ u ≤ xstar`, the rectangle `z = u` certifies `e`. -/
theorem coupled_rectangle_attains (Abar N : Matrix ι ι ℝ) (bbar u xstar : ι → ℝ) (e : ℝ)
    (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) :
    ((∀ i, (N *ᵥ (e • bbar)) i ≤ xstar i) → (∀ i, u i ≤ (N *ᵥ (e • bbar)) i) →
      ∀ t i, worstPath Abar bbar u e t i ≤ xstar i) ∧
    ((∀ i, u i ≤ xstar i) → (∀ i, (Abar *ᵥ u) i + e * bbar i ≤ u i) →
      ∀ t i, worstPath Abar bbar u e t i ≤ xstar i) := by
  have hx := congrFun (coupled_rectangle_from_empty Abar N bbar 0 0 hinv (fun _ => le_rfl) le_rfl).1
  refine ⟨fun hNx hu t i => ?_, fun hux hz t i =>
    (coupled_rectangle_le_rate Abar bbar u u xstar e hA (fun _ => le_rfl) hux hz t i).2⟩
  have hex : Abar *ᵥ (N *ᵥ (e • bbar)) + e • bbar = N *ᵥ (e • bbar) := by
    have hinv' : (1 - Abar) * N = 1 := (mul_eq_one_comm_of_card_eq ι ι ℝ rfl).mp hinv
    have h := congrArg (fun M => M *ᵥ (e • bbar)) hinv'
    simp only [← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec] at h
    rw [sub_eq_iff_eq_add] at h
    exact (add_comm _ _).trans h.symm
  refine (coupled_rectangle_le_rate Abar bbar u (N *ᵥ (e • bbar)) xstar e hA hu hNx (fun j => ?_) t i).2
  have := congrFun hex j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  linarith

/-! ### Proposition 11.4(f): effects that land later, through the weighted register -/

/-- **The weighted stock recovers at least `ρ` (Proposition 11.4(f)).** With `N (1 − Abar) = 1`, `N ≥ 0`, `0 ≤ ρ`,
`ρ · w j ≤ 1`, `0 ≤ A ≤ Abar` and `x ≥ 0` (at least one stock), there is `r ∈ [ρ, 1]` with
`w' (A x + y) = (1 − r) · w' x + w' y` for every `y`. -/
theorem coupled_weighted_recovery [Nonempty ι] (A Abar N : Matrix ι ι ℝ) (x : ι → ℝ) (ρ : ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hinv : N * (1 - Abar) = 1) (hρw : ∀ j, ρ * coupledW N j ≤ 1)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ Abar i j) (hx : ∀ i, 0 ≤ x i) :
    ∃ r, ρ ≤ r ∧ r ≤ 1 ∧ ∀ y : ι → ℝ,
      ∑ i, coupledW N i * ((A *ᵥ x) i + y i) = (1 - r) * ∑ i, coupledW N i * x i + ∑ i, coupledW N i * y i := by
  have hAbar : ∀ i j, 0 ≤ Abar i j := fun i j => le_trans (hA i j).1 (hA i j).2
  obtain ⟨hw1, -, hwA⟩ := coupled_weights N Abar hN hAbar hinv ρ hρw
  set w := coupledW N with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => le_trans zero_le_one (hw1 i)
  set S := ∑ i, w i * x i with hS
  set Q := ∑ i, w i * (A *ᵥ x) i with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw0 i) (mv_nonneg A (fun i j => (hA i j).1) x hx i)
  have hQle : Q ≤ (1 - ρ) * S := by
    have h1 : Q ≤ ∑ i, w i * (Abar *ᵥ x) i := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (mv_mono A (fun i j => (hA i j).1) x x (fun _ => le_rfl) i |>.trans
        (by simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hA i j).2 (hx j))) (hw0 i)
    have h2 : ∑ i, w i * (Abar *ᵥ x) i = ∑ j, (∑ i, w i * Abar i j) * x j := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have h3 : ∑ j, (∑ i, w i * Abar i j) * x j ≤ ∑ j, ((1 - ρ) * w j) * x j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hwA j) (hx j)
    have h4 : ∑ j, ((1 - ρ) * w j) * x j = (1 - ρ) * S := by
      rw [hS, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hsplit : ∀ y : ι → ℝ, ∑ i, w i * ((A *ᵥ x) i + y i) = Q + ∑ i, w i * y i := by
    intro y
    rw [hQ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rcases (show (0 : ℝ) ≤ S from Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hx i)).lt_or_eq with hpos | hzero
  · refine ⟨1 - Q / S, ?_, ?_, fun y => ?_⟩
    · have : Q / S ≤ 1 - ρ := by rw [div_le_iff₀ hpos]; linarith
      linarith
    · have : 0 ≤ Q / S := div_nonneg hQ0 hpos.le
      linarith
    · rw [hsplit y]
      field_simp
      ring
  · refine ⟨1, ?_, le_rfl, fun y => ?_⟩
    · obtain ⟨j⟩ := ‹Nonempty ι›
      nlinarith [hρw j, hw1 j]
    · rw [hsplit y]
      have : Q = 0 := le_antisymm (by rw [← hzero] at hQle; linarith) hQ0
      rw [this]; ring

/-- **Effects that land later, gated on the weighted stock with the register (Proposition 11.4(f)).** Let
`N (1 − Abar) = 1` with `N ≥ 0`, weights `w' = 1'N`, `0 ≤ ρ` with `ρ · w j ≤ 1`, `ystar ≤ w i · xstar i` for every
stock, and `bbar ≥ 0`. Round `s` requests `req s ≥ 0` with recorded latest landing step `s + Δ s`; the register gate
of Proposition 11.1(d) (`Veil.Stock2.regAdm`) is kept on the weighted stock with recovery `ρ`, potency `w' bbar`,
threshold `ystar` and start `U0`, with `w' X 0 ≤ U0 ≤ ystar`. What round `s`'s admitted exposure adds to stock `i` in
step `t` is `L s t i ≥ 0`, zero outside the steps `s … s + Δ s`, and summing over them to at most `bbar i` times the
exposure admitted; the stocks follow `X (t + 1) i = Σ_j A t i j X t j + Σ_{s ≤ t} L s t i` with `0 ≤ A t ≤ Abar` and
`X 0 ≥ 0`. Then on every path, in every round and for every stock, `0 ≤ X t i ≤ ystar / w i ≤ xstar i`. -/
theorem coupled_register_keeps_below [Nonempty ι] (A : ℕ → Matrix ι ι ℝ) (Abar N : Matrix ι ι ℝ)
    (bbar : ι → ℝ) (L : ℕ → ℕ → ι → ℝ) (req : ℕ → ℝ) (Δ : ℕ → ℕ) (X : ℕ → ι → ℝ) (ρ ystar U0 : ℝ)
    (xstar : ι → ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 ≤ ρ) (hρw : ∀ j, ρ * coupledW N j ≤ 1)
    (hA : ∀ t i j, 0 ≤ A t i j ∧ A t i j ≤ Abar i j) (hbbar : ∀ i, 0 ≤ bbar i) (hreq : ∀ t, 0 ≤ req t)
    (hX0 : ∀ i, 0 ≤ X 0 i) (hU0 : ∑ i, coupledW N i * X 0 i ≤ U0) (hU0s : U0 ≤ ystar)
    (hys : ∀ i, ystar ≤ coupledW N i * xstar i)
    (hL0 : ∀ s t i, 0 ≤ L s t i) (hLwin : ∀ s t, (t < s ∨ s + Δ s < t) → ∀ i, L s t i = 0)
    (hLsum : ∀ s i, ∑ t ∈ Finset.Icc s (s + Δ s), L s t i ≤
      bbar i * regAdm ρ (∑ i, coupledW N i * bbar i) ystar U0 req Δ s)
    (hX : ∀ t i, X (t + 1) i = ∑ j, A t i j * X t j + ∑ s ∈ Finset.range (t + 1), L s t i) :
    ∀ t i, 0 ≤ X t i ∧ X t i ≤ ystar / coupledW N i ∧ ystar / coupledW N i ≤ xstar i := by
  have hAbar : ∀ i j, 0 ≤ Abar i j := fun i j => le_trans (hA 0 i j).1 (hA 0 i j).2
  obtain ⟨hw1, -, -⟩ := coupled_weights N Abar hN hAbar hinv ρ hρw
  set w := coupledW N with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => le_trans zero_le_one (hw1 i)
  set g := ∑ i, w i * bbar i with hgdef
  have hg : 0 ≤ g := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hbbar i)
  have hXn : ∀ t i, 0 ≤ X t i := by
    intro t
    induction t with
    | zero => exact hX0
    | succ t ih =>
      intro i
      rw [hX t i]
      exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (hA t i j).1 (ih j))
        (Finset.sum_nonneg fun s _ => hL0 s t i)
  have hrec : ∀ t, ∃ r, ρ ≤ r ∧ r ≤ 1 ∧ ∀ y : ι → ℝ,
      ∑ i, w i * ((A t *ᵥ X t) i + y i) = (1 - r) * ∑ i, w i * X t i + ∑ i, w i * y i :=
    fun t => coupled_weighted_recovery (A t) Abar N (X t) ρ hN hinv hρw (hA t) (hXn t)
  choose r hr1 hr2 hr3 using hrec
  set S : ℕ → ℝ := fun t => ∑ i, w i * X t i with hS
  set Ls : ℕ → ℕ → ℝ := fun s t => ∑ i, w i * L s t i with hLs
  set y : ℕ → ℝ := fun t => ∑ s ∈ Finset.range (t + 1), Ls s t with hy
  have hstep : ∀ t, S (t + 1) = (1 - r t) * S t + y t := by
    intro t
    have h := hr3 t (fun i => ∑ s ∈ Finset.range (t + 1), L s t i)
    have e1 : S (t + 1) = ∑ i, w i * ((A t *ᵥ X t) i + ∑ s ∈ Finset.range (t + 1), L s t i) :=
      Finset.sum_congr rfl fun i _ => by rw [hX t i]; rfl
    have e2 : y t = ∑ i, w i * ∑ s ∈ Finset.range (t + 1), L s t i := by
      simp only [hy, hLs, Finset.mul_sum]
      exact Finset.sum_comm
    rw [e1, h, e2]
  have hLs0 : ∀ s t, 0 ≤ Ls s t := fun s t => Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hL0 s t i)
  have hLswin : ∀ s t, (t < s ∨ s + Δ s < t) → Ls s t = 0 := fun s t h => by
    simp only [hLs, hLwin s t h, mul_zero, Finset.sum_const_zero]
  have hLssum : ∀ s, ∑ t ∈ Finset.Icc s (s + Δ s), Ls s t ≤ g * regAdm ρ g ystar U0 req Δ s := by
    intro s
    have e1 : ∑ t ∈ Finset.Icc s (s + Δ s), Ls s t = ∑ i, w i * ∑ t ∈ Finset.Icc s (s + Δ s), L s t i := by
      simp only [hLs, Finset.mul_sum]
      exact Finset.sum_comm
    rw [e1, hgdef, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hLsum s i) (hw0 i)
  have hS0 : 0 ≤ S 0 := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hX0 i)
  have hreg := register_run_keeps_below S r y Ls req Δ ρ g ystar U0 hρ0 (fun t => ⟨hr1 t, hr2 t⟩) hg hreq hS0
    hU0 hU0s hLs0 hLswin hLssum (fun t => rfl) hstep
  intro t i
  have hwi : 0 < w i := lt_of_lt_of_le zero_lt_one (hw1 i)
  have hSy : S t ≤ ystar := le_trans (hreg t).2.1 (hreg t).2.2
  have h1 : w i * X t i ≤ S t :=
    Finset.single_le_sum (f := fun j => w j * X t j) (fun j _ => mul_nonneg (hw0 j) (hXn t j)) (Finset.mem_univ i)
  refine ⟨hXn t i, ?_, ?_⟩
  · rw [le_div_iff₀ hwi]; linarith
  · rw [div_le_iff₀ hwi]; linarith [hys i]

/-! ### The worked rectangle, the start, and the gap (Proposition 11.4(d)–(e)) -/

/-- **The worked rectangle (Proposition 11.4(e), examples/coupled_rectangle.py).** In the worked example (thresholds
`(1, 1/2)`): `z = (1, 2/5)` meets `Abar z + bbar · 21/50 = z` exactly, so every exposure of at most `21/50 = 0.42` a
round keeps every path from a start below `z` below `z`, with no gate, `14/5 = 2.8` times the weighted gate's `3/20`;
the vector gate run from empty admits `21/50` in every round; from a start known only to lie below `u = (1, 1/2)` the
largest constant exposure safe from the first round is `2/5 = 0.40`, certified by `z = u`, whose next step is at most
`(1, 99/200)`; and at `401/1000` the first stock reaches `10001/10000` in round `1` from `u`. -/
theorem worked_rectangle :
    coupledAbarEx *ᵥ ![1, 2 / 5] + (21 / 50 : ℝ) • coupledBEx = ![1, 2 / 5] ∧
    (∀ (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (b : ℕ → Fin 2 → ℝ) (et : ℕ → ℝ) (X : ℕ → Fin 2 → ℝ),
      (∀ t i j, 0 ≤ A t i j ∧ A t i j ≤ coupledAbarEx i j) → (∀ t i, 0 ≤ b t i ∧ b t i ≤ coupledBEx i) →
      (∀ t, 0 ≤ et t ∧ et t ≤ 21 / 50) → (∀ i, 0 ≤ X 0 i ∧ X 0 i ≤ (![1, 2 / 5] : Fin 2 → ℝ) i) →
      (∀ t i, X (t + 1) i = ∑ j, A t i j * X t j + et t * b t i) →
      ∀ t i, X t i ≤ coupledXEx i) ∧
    (21 / 50 : ℝ) / (3 / 20) = 14 / 5 ∧
    (∀ t, vectorGateAdm coupledAbarEx coupledBEx coupledXEx 0 (fun _ => 21 / 50) t = 21 / 50) ∧
    IsGreatest {e : ℝ | 0 ≤ e ∧ ∀ t i, worstPath coupledAbarEx coupledBEx coupledXEx e t i ≤ coupledXEx i}
      (2 / 5) ∧
    coupledAbarEx *ᵥ coupledXEx + (2 / 5 : ℝ) • coupledBEx = ![1, 99 / 200] ∧
    (coupledAbarEx *ᵥ coupledXEx + (401 / 1000 : ℝ) • coupledBEx) 0 = 10001 / 10000 := by
  obtain ⟨hinv, hN, hA, -⟩ := worked_coupled_example
  have hz : coupledAbarEx *ᵥ ![1, 2 / 5] + (21 / 50 : ℝ) • coupledBEx = ![1, 2 / 5] := by
    ext i; fin_cases i <;> simp [coupledAbarEx, coupledBEx] <;> norm_num
  have hu : coupledAbarEx *ᵥ coupledXEx + (2 / 5 : ℝ) • coupledBEx = ![1, 99 / 200] := by
    ext i; fin_cases i <;> simp [coupledAbarEx, coupledBEx, coupledXEx] <;> norm_num
  have hb : ∀ i, 0 ≤ coupledBEx i := fun i => by fin_cases i <;> simp [coupledBEx]
  refine ⟨hz, ?_, by norm_num, ?_, ⟨⟨by norm_num, ?_⟩, ?_⟩, hu, ?_⟩
  · intro A b et X hAb hbb het hX0 hX t i
    have h := coupled_rectangle_invariant A coupledAbarEx b coupledBEx ![1, 2 / 5] (21 / 50) et X hAb hbb het hX0
      (fun i => by
        have := congrFun hz i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
        linarith) hX t i
    refine le_trans h.2 ?_
    fin_cases i <;> norm_num [coupledXEx]
  · refine coupled_vector_gate_admits_from_empty coupledAbarEx coupledNEx coupledBEx coupledXEx (21 / 50) hN hA hinv
      hb (by norm_num) (fun i => ?_)
    fin_cases i <;> simp [coupledNEx, coupledBEx, coupledXEx, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  · refine (coupled_rectangle_attains coupledAbarEx coupledNEx coupledBEx coupledXEx coupledXEx (2 / 5) hA hinv).2
      (fun _ => le_rfl) (fun i => ?_)
    have := congrFun hu i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    fin_cases i <;> norm_num [coupledXEx]
  · intro e he
    have h := he.2 1 0
    rw [(worstPath_succ _ _ _ _ 0).2, (worstPath_succ _ _ _ _ 0).1] at h
    simp [coupledAbarEx, coupledBEx, coupledXEx] at h
    linarith
  · simp [coupledAbarEx, coupledBEx, coupledXEx]
    norm_num

/-- The upper matrix of the gap example (Proposition 11.4(e)): three stocks, the second taking all of the first and
the third half of each of the other two. -/
noncomputable def coupledA3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 1, 0, 0; 1 / 2, 1 / 2, 0]

/-- **The gap (Proposition 11.4(e)).** With the upper matrix `coupledA3`, exposure adding to the third stock
(`bbar = (0, 0, 1)`), thresholds `(1, 1, 3/5)` and a start below `u = (1, 0, 0)`: the largest constant exposure safe
from the first round is `1/10`, and no rectangle exists for any `e ≥ 0` (`z ≥ (1, 0, 0)` and `Abar z ≤ z` force
`z 2 ≥ 1 > 3/5`); with a third threshold of `2/5` no exposure `e ≥ 0` is safe from that start. -/
theorem rectangle_gap :
    IsGreatest {e : ℝ | 0 ≤ e ∧ ∀ t i, worstPath coupledA3 ![0, 0, 1] ![1, 0, 0] e t i ≤
      (![1, 1, 3 / 5] : Fin 3 → ℝ) i} (1 / 10) ∧
    (¬ ∃ (z : Fin 3 → ℝ) (e : ℝ), 0 ≤ e ∧ (∀ i, (![1, 0, 0] : Fin 3 → ℝ) i ≤ z i) ∧
      (∀ i, z i ≤ (![1, 1, 3 / 5] : Fin 3 → ℝ) i) ∧
      ∀ i, (coupledA3 *ᵥ z) i + e * (![0, 0, 1] : Fin 3 → ℝ) i ≤ z i) ∧
    ∀ e : ℝ, 0 ≤ e → ∃ t i, (![1, 1, 2 / 5] : Fin 3 → ℝ) i < worstPath coupledA3 ![0, 0, 1] ![1, 0, 0] e t i := by
  have hY1 : ∀ e : ℝ, worstPath coupledA3 ![0, 0, 1] ![1, 0, 0] e 1 2 = 1 / 2 + e := by
    intro e
    rw [(worstPath_succ _ _ _ _ 0).2, (worstPath_succ _ _ _ _ 0).1]
    simp [coupledA3]
  refine ⟨⟨⟨by norm_num, ?_⟩, ?_⟩, ?_, fun e he => ⟨1, 2, by rw [hY1]; simp; linarith⟩⟩
  · -- the invariant: Y 0, Y 1 ≥ 0, Y 0 + Y 1 ≤ 1, Y 2 ≤ 3/5
    have hinv : ∀ t, 0 ≤ worstPath coupledA3 ![0, 0, 1] ![1, 0, 0] (1 / 10) t 0 ∧
        0 ≤ worstPath coupledA3 ![0, 0, 1] ![1, 0, 0] (1 / 10) t 1 ∧
        worstPath coupledA3 ![0, 0, 1] ![1, 0, 0] (1 / 10) t 0 +
          worstPath coupledA3 ![0, 0, 1] ![1, 0, 0] (1 / 10) t 1 ≤ 1 ∧
        worstPath coupledA3 ![0, 0, 1] ![1, 0, 0] (1 / 10) t 2 ≤ 3 / 5 := by
      intro t
      induction t with
      | zero => rw [(worstPath_succ _ _ _ _ 0).1]; simp; norm_num
      | succ t ih =>
        rw [(worstPath_succ _ _ _ _ t).2]
        generalize worstPath coupledA3 ![0, 0, 1] ![1, 0, 0] (1 / 10) t = Y at ih ⊢
        simp [coupledA3, dotProduct, Fin.sum_univ_three]
        obtain ⟨h0, h1, h01, -⟩ := ih
        refine ⟨h0, by linarith, by linarith⟩
    intro t i
    obtain ⟨h0, h1, h01, h2⟩ := hinv t
    fin_cases i <;> simp <;> linarith
  · intro e he
    have h := he.2 1 2
    rw [hY1] at h
    simp at h
    linarith
  · rintro ⟨z, e, he, hu, hzx, hz⟩
    have h0 := hu 0
    have h1 := hz 1
    have h2 := hz 2
    have h3 := hzx 2
    simp [coupledA3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2 h3
    nlinarith

end Coupled

/-! ## Proposition 11.7: the sharp bound by the truncated ramp -/

section Window

/-- The lower envelope of Proposition 11.7, part 1: `φ(q) = Σ_s ω s · max 0 (q − d · a_s)`, with ages
`a_s = t + 1 − s`. -/
noncomputable def windowPhi (d : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ) (q : ℝ) : ℝ :=
  ∑ s ∈ S, ω s * max 0 (q - d * ((t + 1 - s : ℤ) : ℝ))

/-- (helper) The age of a past round is a natural number. -/
theorem window_age (t s : ℤ) (hs : s ≤ t) : (0 : ℝ) ≤ ((t + 1 - s : ℤ) : ℝ) := by
  have : (0 : ℤ) ≤ t + 1 - s := by omega
  exact_mod_cast this

/-- **The sharp bound (Proposition 11.7, part 1).** Let `p s ∈ [0, 1]` rise by at most `d` a round, and let weights
`ω s ≥ 0` on a finite set `S` of past rounds `s ≤ t` have `Σ_s ω s · p s ≤ U`. Then `φ(p (t + 1)) ≤ U`. -/
theorem window_sharp (p : ℤ → ℝ) (d U : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ)
    (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) (hrise : ∀ s, p (s + 1) ≤ p s + d) (hω : ∀ s ∈ S, 0 ≤ ω s)
    (hS : ∀ s ∈ S, s ≤ t) (hU : ∑ s ∈ S, ω s * p s ≤ U) :
    windowPhi d t S ω (p (t + 1)) ≤ U := by
  refine le_trans (Finset.sum_le_sum fun s hs => ?_) hU
  apply mul_le_mul_of_nonneg_left _ (hω s hs)
  have hn : (0 : ℤ) ≤ t + 1 - s := by linarith [hS s hs]
  have h := window_rise_le p d hrise (t + 1 - s).toNat s
  have e1 : (((t + 1 - s).toNat : ℕ) : ℤ) = t + 1 - s := Int.toNat_of_nonneg hn
  have e2 : (((t + 1 - s).toNat : ℕ) : ℝ) = ((t + 1 - s : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, e1]
  rw [e1, e2, show s + (t + 1 - s) = t + 1 by ring] at h
  exact max_le (hp s).1 (by linarith)

/-- **The sharp bound is attained (Proposition 11.7, part 1).** For `d ≥ 0` and any `q ∈ [0, 1]` with `φ(q) ≤ U`,
the truncated ramp `p s = max 0 (q − d (t + 1 − s))` for `s ≤ t + 1`, and `q` after, meets every premise and has
`p (t + 1) = q`. -/
theorem window_sharp_attained (d U q : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ) (hd : 0 ≤ d)
    (hq : 0 ≤ q ∧ q ≤ 1) (hS : ∀ s ∈ S, s ≤ t) (hφ : windowPhi d t S ω q ≤ U) :
    ∃ p : ℤ → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧ (∀ s, p (s + 1) ≤ p s + d) ∧
      ∑ s ∈ S, ω s * p s ≤ U ∧ p (t + 1) = q := by
  classical
  refine ⟨fun s => if s ≤ t + 1 then max 0 (q - d * ((t + 1 - s : ℤ) : ℝ)) else q, fun s => ?_, fun s => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · have : (0 : ℝ) ≤ ((t + 1 - s : ℤ) : ℝ) := by
        have : (0 : ℤ) ≤ t + 1 - s := by omega
        exact_mod_cast this
      exact ⟨le_max_left _ _, max_le (by linarith) (by nlinarith)⟩
    · exact hq
  · dsimp only
    by_cases h1 : s + 1 ≤ t + 1
    · have h0 : s ≤ t + 1 := by omega
      simp only [h1, h0, ↓reduceIte]
      have e : ((t + 1 - (s + 1) : ℤ) : ℝ) = ((t + 1 - s : ℤ) : ℝ) - 1 := by push_cast; ring
      rw [e]
      have : q - d * (((t + 1 - s : ℤ) : ℝ) - 1) = (q - d * ((t + 1 - s : ℤ) : ℝ)) + d := by ring
      rw [this]
      simp only [max_def]
      split_ifs <;> linarith
    · simp only [h1, ↓reduceIte]
      by_cases h0 : s ≤ t + 1
      · have hst : s = t + 1 := by omega
        subst hst
        simp only [le_refl, ↓reduceIte, sub_self, Int.cast_zero, mul_zero, sub_zero, max_eq_right hq.1]
        linarith
      · simp only [h0, ↓reduceIte]; linarith
  · dsimp only
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun s hs => ?_)) hφ
    have : s ≤ t + 1 := by linarith [hS s hs]
    simp only [this, ↓reduceIte]
  · dsimp only
    simp only [le_refl, ↓reduceIte, sub_self, Int.cast_zero, mul_zero, sub_zero, max_eq_right hq.1]

/-- (helper) `φ` does not fall as `q` rises. -/
theorem windowPhi_mono (d : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ) (hω : ∀ s ∈ S, 0 ≤ ω s) (q q' : ℝ)
    (h : q ≤ q') : windowPhi d t S ω q ≤ windowPhi d t S ω q' :=
  Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (hω s hs)

/-- (helper) `φ` is continuous. -/
theorem windowPhi_continuous (d : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ) :
    Continuous (windowPhi d t S ω) := by
  unfold windowPhi
  fun_prop

/-- **The largest `q` exists (Proposition 11.7, part 1).** For `d ≥ 0`, `ω ≥ 0` on rounds `s ≤ t` and `U ≥ 0`, the
`q ∈ [0, 1]` with `φ(q) ≤ U` form an interval `[0, q*]`: `q*` exists, and every `q ∈ [0, q*]` has `φ(q) ≤ U`. Every
path that meets the premises of `window_sharp` has `p (t + 1) ≤ q*`. -/
theorem window_sharp_max_exists (d U : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ) (hd : 0 ≤ d)
    (hω : ∀ s ∈ S, 0 ≤ ω s) (hS : ∀ s ∈ S, s ≤ t) (hU : 0 ≤ U) :
    ∃ qs, IsGreatest {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ windowPhi d t S ω q ≤ U} qs ∧
      (∀ q, 0 ≤ q → q ≤ qs → windowPhi d t S ω q ≤ U) ∧
      ∀ p : ℤ → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) → (∀ s, p (s + 1) ≤ p s + d) →
        ∑ s ∈ S, ω s * p s ≤ U → p (t + 1) ≤ qs := by
  set T := {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ windowPhi d t S ω q ≤ U} with hT
  have h0 : windowPhi d t S ω 0 = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have := window_age t s (hS s hs)
    rw [max_eq_left (by nlinarith), mul_zero]
  have hne : T.Nonempty := ⟨0, le_rfl, zero_le_one, by rw [h0]; exact hU⟩
  have hbdd : BddAbove T := ⟨1, fun q hq => hq.2.1⟩
  have hclosed : IsClosed T := by
    have : T = Set.Icc 0 1 ∩ {q | windowPhi d t S ω q ≤ U} := by
      ext q; simp [hT, and_assoc]
    rw [this]
    exact isClosed_Icc.inter (isClosed_le (windowPhi_continuous d t S ω) continuous_const)
  have hmem := hclosed.csSup_mem hne hbdd
  refine ⟨sSup T, ⟨hmem, fun q hq => le_csSup hbdd hq⟩, fun q hq0 hq => ?_, fun p hp hr hpU => ?_⟩
  · exact le_trans (windowPhi_mono d t S ω hω q _ hq) hmem.2.2
  · exact le_csSup hbdd ⟨(hp _).1, (hp _).2, window_sharp p d U t S ω hp hr hω hS hpU⟩

/-- **The simple bound, and when it is the sharp one (Proposition 11.7, part 2).** Let `d ≥ 0`, `ω ≥ 0` sum to `1`
over rounds `s ≤ t`, `U ≥ 0` and `b = U + d · ā` with `ā = Σ_s ω s · a_s` the mean age. Every `q` with `φ(q) ≤ U` has
`q ≤ b`. If `b ≤ 1` and `q*` is the largest `q ∈ [0, 1]` with `φ(q) ≤ U`, then `q* = b` exactly when
`d · a_s ≤ b` at every round with `ω s > 0`, that is when `U ≥ d · (max_{ω_s > 0} a_s − ā)`. -/
theorem window_simple_eq_iff (d U qs : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ) (hd : 0 ≤ d)
    (hω : ∀ s ∈ S, 0 ≤ ω s) (hω1 : ∑ s ∈ S, ω s = 1) (hS : ∀ s ∈ S, s ≤ t) (hU : 0 ≤ U)
    (hb : U + d * ∑ s ∈ S, ω s * ((t + 1 - s : ℤ) : ℝ) ≤ 1)
    (hqs : IsGreatest {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ windowPhi d t S ω q ≤ U} qs) :
    (∀ q, windowPhi d t S ω q ≤ U → q ≤ U + d * ∑ s ∈ S, ω s * ((t + 1 - s : ℤ) : ℝ)) ∧
    (qs = U + d * ∑ s ∈ S, ω s * ((t + 1 - s : ℤ) : ℝ) ↔
      ∀ s ∈ S, 0 < ω s → d * ((t + 1 - s : ℤ) : ℝ) ≤ U + d * ∑ s' ∈ S, ω s' * ((t + 1 - s' : ℤ) : ℝ)) := by
  set abar := ∑ s ∈ S, ω s * ((t + 1 - s : ℤ) : ℝ) with habar
  set b := U + d * abar with hbdef
  have e : ∀ q, ∑ s ∈ S, ω s * (q - d * ((t + 1 - s : ℤ) : ℝ)) = q - d * abar := by
    intro q
    rw [Finset.sum_congr rfl (fun s _ => show ω s * (q - d * ((t + 1 - s : ℤ) : ℝ)) =
      q * ω s - d * (ω s * ((t + 1 - s : ℤ) : ℝ)) by ring), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hω1, mul_one]
  have hlow : ∀ q, q - d * abar ≤ windowPhi d t S ω q := by
    intro q
    rw [← e q]
    exact Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (le_max_right _ _) (hω s hs)
  have hpart : ∀ q, windowPhi d t S ω q ≤ U → q ≤ b := fun q hq => by linarith [hlow q]
  refine ⟨hpart, ⟨fun hq s hs hpos => ?_, fun hc => ?_⟩⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hφ : windowPhi d t S ω b ≤ U := by rw [← hq]; exact hqs.1.2.2
    have hstrict : ∑ s ∈ S, ω s * (b - d * ((t + 1 - s : ℤ) : ℝ)) < windowPhi d t S ω b := by
      refine Finset.sum_lt_sum (fun s hs => mul_le_mul_of_nonneg_left (le_max_right _ _) (hω s hs)) ⟨s, hs, ?_⟩
      rw [max_eq_left (by linarith)]
      nlinarith
    rw [e b] at hstrict
    linarith
  · have hφ : windowPhi d t S ω b = U := by
      have : windowPhi d t S ω b = ∑ s ∈ S, ω s * (b - d * ((t + 1 - s : ℤ) : ℝ)) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rcases (hω s hs).lt_or_eq with hpos | hz
        · rw [max_eq_right (by linarith [hc s hs hpos])]
        · rw [← hz, zero_mul, zero_mul]
      rw [this, e b]; ring
    have habar0 : 0 ≤ abar := Finset.sum_nonneg fun s hs => mul_nonneg (hω s hs) (window_age t s (hS s hs))
    have hb0 : 0 ≤ b := by nlinarith
    have hbT : b ≤ qs := hqs.2 ⟨hb0, hb, le_of_eq hφ⟩
    exact le_antisymm (hpart qs hqs.1.2.2) hbT

/-- (helper) The twenty rounds `0, −1, …, −19` of the worked window, ages `1` to `20` at `t = 0`. -/
theorem window20_phi (q : ℝ) :
    windowPhi (1 / 5000) 0 ((Finset.range 20).image (fun n : ℕ => -(n : ℤ))) (fun _ => 1 / 20) q =
      ∑ n ∈ Finset.range 20, 1 / 20 * max 0 (q - 1 / 5000 * ((n : ℝ) + 1)) := by
  unfold windowPhi
  rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
  refine Finset.sum_congr rfl fun n _ => ?_
  push_cast; ring_nf

/-- **The worked sharp windows (Proposition 11.7, examples/window_sharp.py).** Twenty equally weighted rounds of ages
`1` to `20` (rounds `0, −1, …, −19`, `t = 0`), `d = 1/5000`, `U = 1/10000`: the sharp bound of part 1 is
`1/1000 = 0.0010`, against `22/10000 = 0.0022` from part 3 (`L = 0`, `w = 20`), so a ceiling of `12/10000` is
supported only by the sharp bound. Ages `1` and `2` with weights `9/10` and `1/10`, `U = 1/10`, `d = 1/5`: `U` meets
`U ≥ d (w − 1)/2`, the simple bound of part 2 is `8/25 = 0.32`, and the sharp bound is `14/45 ≈ 0.311`, since the ramp
is not positive at the older round (`d · 2 = 2/5 > 8/25`). -/
theorem worked_window_sharp :
    IsGreatest {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧
      windowPhi (1 / 5000) 0 ((Finset.range 20).image (fun n : ℕ => -(n : ℤ))) (fun _ => 1 / 20) q ≤ 1 / 10000}
      (1 / 1000) ∧
    min (1 : ℝ) (1 / 10000 + 1 / 5000 * (((0 : ℕ) : ℝ) + (((20 : ℕ) : ℝ) + 1) / 2)) = 22 / 10000 ∧
    (1 / 1000 : ℝ) < 12 / 10000 ∧ (12 / 10000 : ℝ) < 22 / 10000 ∧
    IsGreatest {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧
      windowPhi (1 / 5) 0 {0, -1} (fun s => if s = 0 then 9 / 10 else 1 / 10) q ≤ 1 / 10} (14 / 45) ∧
    (1 / 5 : ℝ) * ((2 : ℝ) - 1) / 2 ≤ 1 / 10 ∧
    (1 / 10 : ℝ) + 1 / 5 * ∑ s ∈ ({0, -1} : Finset ℤ),
      (fun s : ℤ => if s = 0 then (9 / 10 : ℝ) else 1 / 10) s * ((0 + 1 - s : ℤ) : ℝ) = 8 / 25 ∧
    (14 / 45 : ℝ) < 8 / 25 ∧ (8 / 25 : ℝ) < 1 / 5 * ((0 + 1 - (-1) : ℤ) : ℝ) := by
  have h2 : ∀ q : ℝ, windowPhi (1 / 5) 0 {0, -1} (fun s => if s = 0 then 9 / 10 else 1 / 10) q =
      9 / 10 * max 0 (q - 1 / 5) + 1 / 10 * max 0 (q - 2 / 5) := by
    intro q
    simp [windowPhi]
    norm_num
  refine ⟨⟨⟨by norm_num, by norm_num, ?_⟩, ?_⟩, ?_, by norm_num, by norm_num, ⟨⟨by norm_num, by norm_num, ?_⟩, ?_⟩,
    by norm_num, ?_, by norm_num, by norm_num⟩
  · rw [window20_phi]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · intro q hq
    obtain ⟨-, -, hφ⟩ := hq
    rw [window20_phi] at hφ
    have hlow : ∑ n ∈ Finset.range 20, (if n < 4 then 1 / 20 * (q - 1 / 5000 * ((n : ℝ) + 1)) else 0) ≤
        ∑ n ∈ Finset.range 20, 1 / 20 * max 0 (q - 1 / 5000 * ((n : ℝ) + 1)) :=
      Finset.sum_le_sum fun n _ => by
        split_ifs
        · exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
        · exact mul_nonneg (by norm_num) (le_max_left _ _)
    have hl := hlow.trans hφ
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hl
    norm_num at hl
    by_contra hlt
    rw [not_le] at hlt
    linarith
  · rw [min_eq_right (by norm_num)]; norm_num
  · rw [h2]; norm_num
  · intro q hq
    obtain ⟨-, -, hφ⟩ := hq
    rw [h2] at hφ
    have a1 := le_max_right 0 (q - 1 / 5)
    have a2 := le_max_left 0 (q - 2 / 5)
    by_contra hlt
    rw [not_le] at hlt
    nlinarith
  · simp
    norm_num

end Window

/-! ## Proposition 10.17 (3)–(4) and the renewal plans of Appendix B, round 5 -/

section Afford

open Filter Topology

/-! ### Proposition 10.17, part 3: divisible exposure -/

/-- **Divisible exposure, the screen (Proposition 10.17(3)).** Let `E0` eligible draws be held, plants funded apart
from the allowance add at most `P`, and `y` units of divisible live exposure, costing `r · y ≤ B` at a charge
`r > 0` a unit, add `D ≤ K · y` independent draws (`K ≥ 0`). If the record reaches `N ≤ E0 + P + D`, then
`N ≤ E0 + P + ⌊K B / r⌋`. -/
theorem afford_screen_divisible (E0 P D N : ℕ) (K y r B : ℝ) (hr : 0 < r) (hK : 0 ≤ K)
    (hcost : r * y ≤ B) (hdraws : (D : ℝ) ≤ K * y) (hreach : N ≤ E0 + P + D) :
    N ≤ E0 + P + ⌊K * B / r⌋₊ := by
  have hyB : y ≤ B / r := by rw [le_div_iff₀ hr]; linarith
  have hD : (D : ℝ) ≤ K * B / r := by
    calc (D : ℝ) ≤ K * y := hdraws
      _ ≤ K * (B / r) := mul_le_mul_of_nonneg_left hyB hK
      _ = K * B / r := by ring
  have : D ≤ ⌊K * B / r⌋₊ := Nat.le_floor hD
  omega

/-- **Divisible exposure, the charges (Proposition 10.17(3)).** With `K > 0` and `r ≥ 0`, a record that reaches
`N ≤ E0 + P + D` from `y` units adding `D ≤ K · y` draws has charges `r · y` of at least `r (N − E0 − P) / K`. -/
theorem afford_charge_divisible (E0 P D N : ℕ) (K y r : ℝ) (hK : 0 < K) (hr : 0 ≤ r)
    (hdraws : (D : ℝ) ≤ K * y) (hreach : N ≤ E0 + P + D) :
    r * (((N : ℝ) - E0 - P) / K) ≤ r * y := by
  apply mul_le_mul_of_nonneg_left _ hr
  rw [div_le_iff₀ hK]
  have : (N : ℝ) ≤ E0 + P + D := by exact_mod_cast hreach
  linarith

/-- **Whole and divisible exposure (Proposition 10.17(3), examples/renewal_designs.py part E).** At `B = 1/2`,
`r = 1` and `K = 2`, whole units buy `K ⌊B / r⌋ = 0` draws and divisible exposure `⌊K B / r⌋ = 1`. -/
theorem worked_divisible : 2 * ⌊(1 / 2 : ℝ) / 1⌋₊ = 0 ∧ ⌊(2 : ℝ) * (1 / 2) / 1⌋₊ = 1 := by
  constructor
  · rw [Nat.floor_eq_zero.mpr (by norm_num)]
  · norm_num

/-! ### Proposition 10.17, part 4: no plan with a bounded number of plants is uniform -/

/-- The chance of the record `h` of `n` independent plants, each passing (`true`) with chance `v`. -/
noncomputable def plantLaw (n : ℕ) (v : ℝ) (h : Fin n → Bool) : ℝ := ∏ i, if h i then v else 1 - v

/-- The chance that a plan grading at most `n` plants certifies, when each passes with chance `v`: `cert h` is the
chance that the plan certifies on the record `h` of the `n` plants (a plan that stops early, or grades fewer,
ignores the rest; a randomized plan has `cert h ∈ [0, 1]`). -/
noncomputable def planChance (n : ℕ) (cert : (Fin n → Bool) → ℝ) (v : ℝ) : ℝ :=
  ∑ h, cert h * plantLaw n v h

/-- **No plan with a plant count fixed in advance is uniform (Proposition 10.17(4)).** Let a plan grade at most `n`
plants, `n` fixed in advance, and certify a bound at or below `x < 1` validly: its chance of certifying is at most
`δc` at every rate `v ∈ (x, 1]`. Then its chance of certifying is at most `δc` at `v = x`, and for every `β > δc`
it is below `β` at every rate in some interval `(x − η, x]`, `η > 0`: no such plan certifies with chance `β` at every
rate below `x`. -/
theorem bounded_plan_not_uniform (n : ℕ) (cert : (Fin n → Bool) → ℝ) (x δc β : ℝ) (hx : x < 1) (hβ : δc < β)
    (hvalid : ∀ v, x < v → v ≤ 1 → planChance n cert v ≤ δc) :
    planChance n cert x ≤ δc ∧ ∃ η > 0, ∀ v, x - η < v → v ≤ x → planChance n cert v < β := by
  have hfac : ∀ (h : Fin n → Bool) (i : Fin n), Continuous (fun v : ℝ => if h i then v else 1 - v) := by
    intro h i
    by_cases hh : h i = true
    · simp only [hh, ↓reduceIte]; exact continuous_id
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]; fun_prop
  have hpl : ∀ h, Continuous (fun v => plantLaw n v h) := fun h =>
    continuous_finsetProd _ fun i _ => hfac h i
  have hcont : Continuous (planChance n cert) := by
    have e : planChance n cert = fun v => ∑ h, cert h * plantLaw n v h := rfl
    rw [e]
    exact continuous_finsetSum _ fun h _ => continuous_const.mul (hpl h)
  have hx' : planChance n cert x ≤ δc := by
    have ht : Tendsto (planChance n cert) (𝓝[>] x) (𝓝 (planChance n cert x)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    have hmem : Set.Ioo x 1 ∈ 𝓝[>] x := Ioo_mem_nhdsGT hx
    filter_upwards [hmem] with v hv
    exact hvalid v hv.1 hv.2.le
  refine ⟨hx', ?_⟩
  have hev : ∀ᶠ v in 𝓝 x, planChance n cert v < β :=
    hcont.continuousAt.eventually_lt continuousAt_const (lt_of_le_of_lt hx' hβ)
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨η, hη, fun v hv1 hv2 => hball ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **The fixed-look plan is such a plan (Proposition 10.17(4), Appendix B round 5).** Grading `n` plants once and
renewing when at most `k` pass is the plan with `cert h = 1` when at most `k` of the record `h` pass; for every
`β > δc`, if it is valid at level `δc` above `x < 1`, then it renews with chance below `β` at every rate in some
interval `(x − η, x]`. -/
theorem fixed_look_not_uniform (n k : ℕ) (x δc β : ℝ) (hx : x < 1) (hβ : δc < β)
    (hvalid : ∀ v, x < v → v ≤ 1 →
      planChance n (fun h => if (Finset.univ.filter (fun i => h i = true)).card ≤ k then 1 else 0) v ≤ δc) :
    ∃ η > 0, ∀ v, x - η < v → v ≤ x →
      planChance n (fun h => if (Finset.univ.filter (fun i => h i = true)).card ≤ k then 1 else 0) v < β := by
  exact (bounded_plan_not_uniform n _ x δc β hx hβ hvalid).2

/-! ### The binomial chance of a fixed-look plan, and the worked plans of Appendix B, round 5 -/

/-- `P_v(X ≤ k)` for `X` binomial with `n` trials of chance `v`: the chance that a fixed-look plan of `n` plants
with cutoff `k` renews when each plant passes with chance `v`. Irreducible, so that elaboration never unfolds it. -/
@[irreducible] noncomputable def binCdf (n k : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * v ^ j * (1 - v) ^ (n - j)

/-- (helper) `P_v(X < m)`. -/
noncomputable def binBelow (n m : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (n.choose j : ℝ) * v ^ j * (1 - v) ^ (n - j)

/-- (helper) Pascal's rule for the binomial terms. -/
theorem binTerm_succ (n j : ℕ) (v : ℝ) :
    ((n + 1).choose (j + 1) : ℝ) * v ^ (j + 1) * (1 - v) ^ (n + 1 - (j + 1)) =
      v * ((n.choose j : ℝ) * v ^ j * (1 - v) ^ (n - j)) +
      (1 - v) * ((n.choose (j + 1) : ℝ) * v ^ (j + 1) * (1 - v) ^ (n - (j + 1))) := by
  rw [Nat.choose_succ_succ, Nat.cast_add]
  rcases Nat.lt_or_ge j n with h | h
  · have e1 : n + 1 - (j + 1) = n - j := by omega
    have e2 : n - j = (n - (j + 1)) + 1 := by omega
    rw [e1, e2, pow_succ]
    ring
  · have hz : n.choose (j + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hz, Nat.cast_zero]
    have e1 : n + 1 - (j + 1) = n - j := by omega
    rw [e1]
    ring

/-- (helper) Conditioning on the last plant: `P_{n+1}(X < m + 1) = (1 − v) P_n(X < m + 1) + v P_n(X < m)`. -/
theorem binBelow_succ (n m : ℕ) (v : ℝ) :
    binBelow (n + 1) (m + 1) v = (1 - v) * binBelow n (m + 1) v + v * binBelow n m v := by
  unfold binBelow
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => (n.choose j : ℝ) * v ^ j * (1 - v) ^ (n - j))]
  simp only [binTerm_succ, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
  rw [pow_succ]
  ring

/-- (helper) Terms are nonnegative on `[0, 1]`, so `P_v(X < m)` does not fall with `m`. -/
theorem binBelow_mono (n m : ℕ) (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) : binBelow n m v ≤ binBelow n (m + 1) v := by
  unfold binBelow
  rw [Finset.sum_range_succ]
  have : 0 ≤ (n.choose m : ℝ) * v ^ m * (1 - v) ^ (n - m) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hv.1 _)) (pow_nonneg (by linarith) _)
  linarith

/-- (helper) `P_v(X < m)` does not rise with `v` on `[0, 1]`. -/
theorem binBelow_antitone : ∀ (n m : ℕ) (v w : ℝ), 0 ≤ v → v ≤ w → w ≤ 1 → binBelow n m w ≤ binBelow n m v := by
  intro n
  induction n with
  | zero =>
    intro m v w _ _ _
    unfold binBelow
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · rw [Nat.choose_eq_zero_of_lt h]; simp
  | succ n ih =>
    intro m v w hv hvw hw
    rcases m with _ | m
    · simp [binBelow]
    · rw [binBelow_succ, binBelow_succ]
      have ha := ih (m + 1) v w hv hvw hw
      have hb := ih m v w hv hvw hw
      have hba : binBelow n m v ≤ binBelow n (m + 1) v := binBelow_mono n m v ⟨hv, le_trans hvw hw⟩
      have hb0 : 0 ≤ binBelow n m w := by
        unfold binBelow
        exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (le_trans hv hvw) _)) (pow_nonneg (by linarith) _)
      nlinarith [mul_le_mul_of_nonneg_left ha (by linarith : (0 : ℝ) ≤ 1 - w),
        mul_le_mul_of_nonneg_left hb (le_trans hv hvw)]

/-- **The renewal chance falls as the pass chance rises (Proposition 10.17(4), Appendix B round 5).**
`v ↦ P_v(X ≤ k) = Σ_{j ≤ k} C(n, j) v^j (1 − v)^(n − j)` does not rise on `[0, 1]`; so a fixed-look plan with
`P_{p0}(X ≤ k) ≤ α` is valid at level `α` for the bound `p0`: its chance of renewing is at most `α` at every rate
`v ≥ p0`. -/
theorem binom_cdf_antitoneOn (n k : ℕ) : AntitoneOn (fun v : ℝ =>
    ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * v ^ j * (1 - v) ^ (n - j)) (Set.Icc 0 1) := by
  intro v hv w hw hvw
  exact binBelow_antitone n (k + 1) v w hv.1 hvw hw.2

/-- (helper) The binomial terms in integers, by the recurrence `t (j + 1) = t j (n − j) a / ((j + 1) c)`: from step
`j` with term `t` and running sum `s`, `f` more steps. -/
def binAcc (n a c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s => s
  | f + 1, j, t, s => binAcc n a c f (j + 1) (t * (n - j) * a / ((j + 1) * c)) (s + t)

/-- (helper) The recurrence of `binAcc` is exact: `C(n, j) a^j c^(n−j) (n − j) a = C(n, j+1) a^(j+1) c^(n−j−1) (j + 1) c`. -/
theorem binAcc_step (n a c j : ℕ) (hc : 0 < c) :
    n.choose j * a ^ j * c ^ (n - j) * (n - j) * a / ((j + 1) * c) = n.choose (j + 1) * a ^ (j + 1) * c ^ (n - (j + 1)) := by
  rcases Nat.lt_or_ge j n with h | h
  · have e : n.choose j * a ^ j * c ^ (n - j) * (n - j) * a =
        n.choose (j + 1) * a ^ (j + 1) * c ^ (n - (j + 1)) * ((j + 1) * c) := by
      have h1 := Nat.choose_succ_right_eq n j
      have e2 : n - j = (n - (j + 1)) + 1 := by omega
      rw [e2, pow_succ]
      rw [← e2]
      calc n.choose j * a ^ j * (c ^ (n - (j + 1)) * c) * (n - j) * a
          = (n.choose j * (n - j)) * a ^ (j + 1) * c ^ (n - (j + 1)) * c := by ring
        _ = (n.choose (j + 1) * (j + 1)) * a ^ (j + 1) * c ^ (n - (j + 1)) * c := by rw [h1]
        _ = _ := by ring
    rw [e, Nat.mul_div_cancel _ (by positivity)]
  · have h0 : n - j = 0 := by omega
    rw [h0, Nat.choose_eq_zero_of_lt (by omega : n < j + 1)]
    simp

/-- (helper) What `binAcc` computes: the running sum plus the terms `j … j + f − 1`. -/
theorem binAcc_eq (n a c : ℕ) (hc : 0 < c) : ∀ f j s,
    binAcc n a c f j (n.choose j * a ^ j * c ^ (n - j)) s =
      s + ∑ i ∈ Finset.Ico j (j + f), n.choose i * a ^ i * c ^ (n - i) := by
  intro f
  induction f with
  | zero => intro j s; simp [binAcc]
  | succ f ih =>
    intro j s
    rw [binAcc, binAcc_step n a c j hc, ih (j + 1)]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < j + (f + 1))]
    rw [show j + (f + 1) = j + 1 + f by ring]
    ring

/-- (helper) `P_{a/(a+c)}(X ≤ k)` as a quotient of integers computed by `binAcc`. -/
theorem binCdf_eq_binAcc (n k a c : ℕ) (hc : 0 < c) :
    binCdf n k ((a : ℝ) / (a + c)) = (binAcc n a c (k + 1) 0 (c ^ n) 0 : ℕ) / ((a + c : ℕ) : ℝ) ^ n := by
  have h := binAcc_eq n a c hc (k + 1) 0 0
  simp only [Nat.choose_zero_right, pow_zero, one_mul, Nat.sub_zero, zero_add] at h
  rw [h, ← Finset.range_eq_Ico]
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hb : (0 : ℝ) < (a : ℝ) + c := by positivity
  unfold binCdf
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.lt_or_ge n j with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; simp
  · have e : (1 : ℝ) - a / (a + c) = c / (a + c) := by field_simp; ring
    rw [e, div_pow, div_pow]
    have : ((a : ℝ) + c) ^ n = ((a : ℝ) + c) ^ j * ((a : ℝ) + c) ^ (n - j) := by
      rw [← pow_add, Nat.add_sub_cancel' h]
    rw [this]
    field_simp

/-- (helper) An upper bound on `P_{a/(a+c)}(X ≤ k)` from an inequality between integers. -/
theorem binCdf_le_of_nat (n k a c P Q : ℕ) (v x : ℝ) (hv : v = (a : ℝ) / (a + c))
    (hx : x = (P : ℝ) / Q) (hc : 0 < c) (hQ : 0 < Q)
    (h : Q * binAcc n a c (k + 1) 0 (c ^ n) 0 ≤ P * (a + c) ^ n) :
    binCdf n k v ≤ x := by
  rw [hv, hx, binCdf_eq_binAcc n k a c hc, div_le_div_iff₀ (by positivity) (by exact_mod_cast hQ)]
  exact_mod_cast (by linarith [h] : binAcc n a c (k + 1) 0 (c ^ n) 0 * Q ≤ P * (a + c) ^ n)

/-- (helper) A lower bound on `P_{a/(a+c)}(X ≤ k)` from an inequality between integers. -/
theorem binCdf_ge_of_nat (n k a c P Q : ℕ) (v x : ℝ) (hv : v = (a : ℝ) / (a + c))
    (hx : x = (P : ℝ) / Q) (hc : 0 < c) (hQ : 0 < Q)
    (h : P * (a + c) ^ n ≤ Q * binAcc n a c (k + 1) 0 (c ^ n) 0) :
    x ≤ binCdf n k v := by
  rw [hv, hx, binCdf_eq_binAcc n k a c hc, div_le_div_iff₀ (by exact_mod_cast hQ) (by positivity)]
  exact_mod_cast (by linarith [h] : P * (a + c) ^ n ≤ binAcc n a c (k + 1) 0 (c ^ n) 0 * Q)

/-- (helper) A strict lower bound on `P_{a/(a+c)}(X ≤ k)` from an inequality between integers. -/
theorem binCdf_gt_of_nat (n k a c P Q : ℕ) (v x : ℝ) (hv : v = (a : ℝ) / (a + c))
    (hx : x = (P : ℝ) / Q) (hc : 0 < c) (hQ : 0 < Q)
    (h : P * (a + c) ^ n < Q * binAcc n a c (k + 1) 0 (c ^ n) 0) :
    x < binCdf n k v := by
  rw [hv, hx, binCdf_eq_binAcc n k a c hc, div_lt_div_iff₀ (by exact_mod_cast hQ) (by positivity)]
  exact_mod_cast (by linarith [h] : P * (a + c) ^ n < binAcc n a c (k + 1) 0 (c ^ n) 0 * Q)

/-- (helper) A strict upper bound on `P_{a/(a+c)}(X ≤ k)` from an inequality between integers. -/
theorem binCdf_lt_of_nat (n k a c P Q : ℕ) (v x : ℝ) (hv : v = (a : ℝ) / (a + c))
    (hx : x = (P : ℝ) / Q) (hc : 0 < c) (hQ : 0 < Q)
    (h : Q * binAcc n a c (k + 1) 0 (c ^ n) 0 < P * (a + c) ^ n) :
    binCdf n k v < x := by
  rw [hv, hx, binCdf_eq_binAcc n k a c hc, div_lt_div_iff₀ (by positivity) (by exact_mod_cast hQ)]
  exact_mod_cast (by linarith [h] : binAcc n a c (k + 1) 0 (c ^ n) 0 * Q < P * (a + c) ^ n)

/-- **The renewal figures of Appendix B, round 5 (examples/renewal_designs.out, parts A and B).** With the level
`α = 1/80000 = 1.25 · 10⁻⁵` and the bound `p0 = 47/500`: `115` clean plants certify `π₁ ≤ p0` at `1/80000` and
`114` do not, against `92` and `91` at `1/8000`; all `115` are clean with chance `(19/20)^115`, `0.274293 %` to six
places, at a pass chance of `1/20`, and `(23/25)^115`, `0.006849 %`, at `2/25`. The fixed-look plan of `1080`
plants renewing on at most `63` passes has renewal chance at most `α` at `p0` (and one more pass allowed exceeds it),
and renews with chance `90.5302 %` to four places at `1/20`; the plan of `12384` plants renewing on at most `1029`
passes has renewal chance at most `α` at `p0` (one more pass exceeds it) and renews with chance `90.0007 %` at
`2/25`. Each renewal chance is at least `9/10` at its planning value. -/
theorem worked_renewal_plans :
    (453 / 500 : ℝ) ^ 115 ≤ 1 / 80000 ∧ 1 / 80000 < (453 / 500 : ℝ) ^ 114 ∧
    (453 / 500 : ℝ) ^ 92 ≤ 1 / 8000 ∧ 1 / 8000 < (453 / 500 : ℝ) ^ 91 ∧
    2742925 / 10 ^ 9 ≤ (19 / 20 : ℝ) ^ 115 ∧ (19 / 20 : ℝ) ^ 115 < 2742935 / 10 ^ 9 ∧
    68485 / 10 ^ 9 ≤ (23 / 25 : ℝ) ^ 115 ∧ (23 / 25 : ℝ) ^ 115 < 68495 / 10 ^ 9 ∧
    binCdf 1080 63 (47 / 500) ≤ 1 / 80000 ∧ 1 / 80000 < binCdf 1080 64 (47 / 500) ∧
    9053015 / 10 ^ 7 ≤ binCdf 1080 63 (1 / 20) ∧ binCdf 1080 63 (1 / 20) < 9053025 / 10 ^ 7 ∧
    binCdf 12384 1029 (47 / 500) ≤ 1 / 80000 ∧ 1 / 80000 < binCdf 12384 1030 (47 / 500) ∧
    9000065 / 10 ^ 7 ≤ binCdf 12384 1029 (2 / 25) ∧ binCdf 12384 1029 (2 / 25) < 9000075 / 10 ^ 7 ∧
    (1 / 80000 : ℝ) = 125 / 10 ^ 7 ∧ (9 / 10 : ℝ) ≤ 9000065 / 10 ^ 7 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num⟩
  · exact binCdf_le_of_nat 1080 63 47 453 1 80000 _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact binCdf_gt_of_nat 1080 64 47 453 1 80000 _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact binCdf_ge_of_nat 1080 63 1 19 9053015 (10 ^ 7) _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact binCdf_lt_of_nat 1080 63 1 19 9053025 (10 ^ 7) _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact binCdf_le_of_nat 12384 1029 47 453 1 80000 _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact binCdf_gt_of_nat 12384 1030 47 453 1 80000 _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact binCdf_ge_of_nat 12384 1029 2 23 9000065 (10 ^ 7) _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact binCdf_lt_of_nat 12384 1029 2 23 9000075 (10 ^ 7) _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)

/-- **The two plans are valid at `1/80000` for the bound `47/500` (Appendix B, round 5).** Their renewal chance is at
most `1/80000` at every pass chance `v ∈ [47/500, 1]`, since it falls as the pass chance rises. -/
theorem worked_renewal_valid :
    (∀ v : ℝ, 47 / 500 ≤ v → v ≤ 1 → binCdf 1080 63 v ≤ 1 / 80000) ∧
    (∀ v : ℝ, 47 / 500 ≤ v → v ≤ 1 → binCdf 12384 1029 v ≤ 1 / 80000) := by
  obtain ⟨-, -, -, -, -, -, -, -, h1, -, -, -, h2, -⟩ := worked_renewal_plans
  have e : ∀ n k v, binCdf n k v =
      ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * v ^ j * (1 - v) ^ (n - j) := fun n k v => by
    unfold binCdf; rfl
  rw [e] at h1 h2
  refine ⟨fun v hv hv1 => ?_, fun v hv hv1 => ?_⟩
  · rw [e]; exact le_trans (binom_cdf_antitoneOn 1080 63 ⟨by norm_num, by norm_num⟩ ⟨by linarith, hv1⟩ hv) h1
  · rw [e]; exact le_trans (binom_cdf_antitoneOn 12384 1029 ⟨by norm_num, by norm_num⟩ ⟨by linarith, hv1⟩ hv) h2

/-- (helper) `P_v(X < m)` does not fall with `m`. -/
theorem binBelow_mono_le (n : ℕ) (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) (m m' : ℕ) (h : m ≤ m') :
    binBelow n m v ≤ binBelow n m' v := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (binBelow_mono n _ v hv)

/-- (helper) `P_v(X < m)` does not rise with the number of plants. -/
theorem binBelow_anti_n (m : ℕ) (v : ℝ) (hv : 0 ≤ v ∧ v ≤ 1) (n n' : ℕ) (h : n ≤ n') :
    binBelow n' m v ≤ binBelow n m v := by
  induction h with
  | refl => exact le_rfl
  | @step n'' _ ih =>
    refine le_trans ?_ ih
    rcases m with _ | m
    · simp [binBelow]
    · rw [binBelow_succ]
      have := binBelow_mono n'' m v hv
      nlinarith [hv.1, hv.2]

/-- (helper) `binCdf` is `binBelow` with one more term. -/
theorem binCdf_eq_below (n k : ℕ) (v : ℝ) : binCdf n k v = binBelow n (k + 1) v := by
  unfold binCdf binBelow; rfl

/-- (helper) A block of plan sizes `[n1, n2)` with the cutoff bound `K1`: at `n2 − 1` plants no cutoff of `K1` or more
is valid at level `αP / αQ` for the bound `a0 / (a0 + c0)`, and at `n1` plants the cutoff `K1 − 1` renews with chance
below `tP / tQ` at `a / (a + c)`. -/
def blockOK (a0 c0 a c αP αQ tP tQ : ℕ) (b : ℕ × ℕ × ℕ) : Bool :=
  decide (b.1 < b.2.1) &&
  decide (αP * (a0 + c0) ^ (b.2.1 - 1) < αQ * binAcc (b.2.1 - 1) a0 c0 (b.2.2 + 1) 0 (c0 ^ (b.2.1 - 1)) 0) &&
  (b.2.2 == 0 || decide (tQ * binAcc b.1 a c b.2.2 0 (c ^ b.1) 0 < tP * (a + c) ^ b.1))

/-- (helper) Blocks that cover the plan sizes from `lo` to `N`, one after the other. -/
def chainOK (a0 c0 a c αP αQ tP tQ N : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | lo, [] => decide (N ≤ lo)
  | lo, b :: bs => decide (b.1 = lo) && blockOK a0 c0 a c αP αQ tP tQ b && chainOK a0 c0 a c αP αQ tP tQ N b.2.1 bs

/-- (helper) What a block proves. -/
theorem blockOK_sound (a0 c0 a c αP αQ tP tQ : ℕ) (hc0 : 0 < c0) (hc : 0 < c) (hαQ : 0 < αQ) (htQ : 0 < tQ)
    (b : ℕ × ℕ × ℕ) (hb : blockOK a0 c0 a c αP αQ tP tQ b = true) (n : ℕ) (h1 : b.1 ≤ n) (h2 : n < b.2.1) (k : ℕ)
    (hval : binCdf n k ((a0 : ℝ) / (a0 + c0)) ≤ (αP : ℝ) / αQ) :
    binCdf n k ((a : ℝ) / (a + c)) < (tP : ℝ) / tQ := by
  obtain ⟨n1, n2, K1⟩ := b
  simp only [blockOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  obtain ⟨⟨-, ha⟩, hb⟩ := hb
  simp only at h1 h2 ha hb
  have hv0 : (0 : ℝ) ≤ (a0 : ℝ) / (a0 + c0) ∧ (a0 : ℝ) / (a0 + c0) ≤ 1 := by
    have : (0 : ℝ) < c0 := by exact_mod_cast hc0
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; linarith
  have hv : (0 : ℝ) ≤ (a : ℝ) / (a + c) ∧ (a : ℝ) / (a + c) ≤ 1 := by
    have : (0 : ℝ) < c := by exact_mod_cast hc
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]; linarith
  have hgt := binCdf_gt_of_nat (n2 - 1) K1 a0 c0 αP αQ _ _ rfl rfl hc0 hαQ ha
  have hk : k < K1 := by
    by_contra hk
    rw [not_lt] at hk
    have e1 : binCdf (n2 - 1) K1 ((a0 : ℝ) / (a0 + c0)) ≤ binCdf (n2 - 1) k ((a0 : ℝ) / (a0 + c0)) := by
      rw [binCdf_eq_below, binCdf_eq_below]; exact binBelow_mono_le _ _ hv0 _ _ (by omega)
    have e2 : binCdf (n2 - 1) k ((a0 : ℝ) / (a0 + c0)) ≤ binCdf n k ((a0 : ℝ) / (a0 + c0)) := by
      rw [binCdf_eq_below, binCdf_eq_below]; exact binBelow_anti_n _ _ hv0 _ _ (by omega)
    linarith
  rcases hb with hK | hb
  · omega
  · obtain ⟨K, rfl⟩ : ∃ K, K1 = K + 1 := ⟨K1 - 1, by omega⟩
    have hlt := binCdf_lt_of_nat n1 K a c tP tQ _ _ rfl rfl hc htQ hb
    have e1 : binCdf n k ((a : ℝ) / (a + c)) ≤ binCdf n K ((a : ℝ) / (a + c)) := by
      rw [binCdf_eq_below, binCdf_eq_below]; exact binBelow_mono_le _ _ hv _ _ (by omega)
    have e2 : binCdf n K ((a : ℝ) / (a + c)) ≤ binCdf n1 K ((a : ℝ) / (a + c)) := by
      rw [binCdf_eq_below, binCdf_eq_below]; exact binBelow_anti_n _ _ hv _ _ h1
    linarith

/-- (helper) What a chain of blocks proves. -/
theorem chainOK_sound (a0 c0 a c αP αQ tP tQ N : ℕ) (hc0 : 0 < c0) (hc : 0 < c) (hαQ : 0 < αQ) (htQ : 0 < tQ) :
    ∀ (bs : List (ℕ × ℕ × ℕ)) (lo : ℕ), chainOK a0 c0 a c αP αQ tP tQ N lo bs = true →
      ∀ n, lo ≤ n → n < N → ∀ k, binCdf n k ((a0 : ℝ) / (a0 + c0)) ≤ (αP : ℝ) / αQ →
        binCdf n k ((a : ℝ) / (a + c)) < (tP : ℝ) / tQ := by
  intro bs
  induction bs with
  | nil => intro lo h n hn hN; simp [chainOK] at h; omega
  | cons b bs ih =>
    intro lo h n hn hN k hval
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlo, hb⟩, hrest⟩ := h
    by_cases hn2 : n < b.2.1
    · exact blockOK_sound a0 c0 a c αP αQ tP tQ hc0 hc hαQ htQ b hb n (by omega) hn2 k hval
    · exact ih b.2.1 hrest n (by omega) hN k hval

/-- **The least plans (Appendix B, round 5, examples/renewal_designs.py part B).** No fixed-look plan of fewer
plants does as well: for every `n < 1080` and every cutoff `k` with renewal chance at most `1/80000` at `47/500`, the
plan renews with chance below `9/10` at `1/20`; and for every `n < 12384` and every such cutoff, below `9/10` at
`2/25`. With `worked_renewal_plans`, `(1080, 63)` and `(12384, 1029)` are the least such plans. -/
theorem worked_renewal_least :
    (∀ n < 1080, ∀ k, binCdf n k (47 / 500) ≤ 1 / 80000 → binCdf n k (1 / 20) < 9 / 10) ∧
    (∀ n < 12384, ∀ k, binCdf n k (47 / 500) ≤ 1 / 80000 → binCdf n k (2 / 25) < 9 / 10) := by
  have r1 : (47 / 500 : ℝ) = ((47 : ℕ) : ℝ) / ((47 : ℕ) + (453 : ℕ)) := by norm_num
  have r2 : (1 / 20 : ℝ) = ((1 : ℕ) : ℝ) / ((1 : ℕ) + (19 : ℕ)) := by norm_num
  have r3 : (2 / 25 : ℝ) = ((2 : ℕ) : ℝ) / ((2 : ℕ) + (23 : ℕ)) := by norm_num
  have q1 : (1 / 80000 : ℝ) = ((1 : ℕ) : ℝ) / ((80000 : ℕ) : ℝ) := by norm_num
  have q2 : (9 / 10 : ℝ) = ((9 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) := by norm_num
  have c1 := chainOK_sound 47 453 1 19 1 80000 9 10 1080 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    [(0, 115, 0), (115, 301, 9), (301, 478, 20), (478, 626, 30), (626, 740, 38), (740, 837, 45), (837, 906, 50),
      (906, 960, 54), (960, 1000, 57), (1000, 1027, 59), (1027, 1040, 60), (1040, 1054, 61), (1054, 1067, 62),
      (1067, 1080, 63)] 0 (by decide +kernel)
  have c2 := chainOK_sound 47 453 2 23 1 80000 9 10 12384 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    [(0, 115, 0), (115, 368, 13), (368, 712, 36), (712, 1120, 66), (1120, 1574, 101), (1574, 2064, 140),
      (2064, 2569, 181), (2569, 3079, 223), (3079, 3595, 266), (3595, 4107, 309), (4107, 4603, 351),
      (4603, 5084, 392), (5084, 5552, 432), (5552, 5994, 470), (5994, 6423, 507), (6423, 6828, 542),
      (6828, 7209, 575), (7209, 7566, 606), (7566, 7911, 636), (7911, 8232, 664), (8232, 8530, 690),
      (8530, 8816, 715), (8816, 9079, 738), (9079, 9330, 760), (9330, 9558, 780), (9558, 9775, 799),
      (9775, 9968, 816), (9968, 10151, 832), (10151, 10321, 847), (10321, 10480, 861), (10480, 10628, 874),
      (10628, 10764, 886), (10764, 10889, 897), (10889, 11003, 907), (11003, 11116, 917), (11116, 11218, 926),
      (11218, 11309, 934), (11309, 11400, 942), (11400, 11479, 949), (11479, 11558, 956), (11558, 11626, 962),
      (11626, 11694, 968), (11694, 11751, 973), (11751, 11807, 978), (11807, 11853, 982), (11853, 11898, 986),
      (11898, 11943, 990), (11943, 11988, 994), (11988, 12022, 997), (12022, 12056, 1000),
      (12056, 12090, 1003), (12090, 12124, 1006), (12124, 12147, 1008), (12147, 12169, 1010),
      (12169, 12192, 1012), (12192, 12215, 1014), (12215, 12237, 1016), (12237, 12260, 1018),
      (12260, 12271, 1019), (12271, 12282, 1020), (12282, 12294, 1021), (12294, 12305, 1022),
      (12305, 12316, 1023), (12316, 12328, 1024), (12328, 12339, 1025), (12339, 12350, 1026),
      (12350, 12362, 1027), (12362, 12373, 1028), (12373, 12384, 1029)] 0 (by decide +kernel)
  refine ⟨fun n hn k hk => ?_, fun n hn k hk => ?_⟩
  · rw [r2, q2]; rw [r1, q1] at hk; exact c1 n (Nat.zero_le _) hn k hk
  · rw [r3, q2]; rw [r1, q1] at hk; exact c2 n (Nat.zero_le _) hn k hk

end Afford

/-! ## Section S4: the checked instance, optimal over every feasible allocation -/

section Sweep

open Veil

/-- The instance of Section S4 (`examples/tiers_sweep.py`): `n = 5` parties, the adversary holds `m = 3`,
`c = 249/1000`, allotment `1`. -/
noncomputable def s4C : ℝ := 249 / 1000

/-- The records `u` of the instance. -/
noncomputable def s4U : Fin 5 → ℝ := ![1121 / 1000, 729 / 500, 16 / 125, 231 / 200, 61 / 500]

/-- The demands `D` of the instance. -/
noncomputable def s4D : Fin 5 → ℝ := ![1287 / 1000, 441 / 1000, 259 / 250, 1413 / 1000, 277 / 250]

/-- A feasible allocation: `0 ≤ e ≤ D` and `c · Top_3(e) + Σ_p u_p e_p ≤ 1`. -/
def s4Feasible (e : Fin 5 → ℝ) : Prop :=
  (∀ p, 0 ≤ e p ∧ e p ≤ s4D p) ∧ s4C * topSum 3 e + ∑ p, s4U p * e p ≤ 1

/-- The role-lottery value of an allocation `e` with a floor `φ` it serves (`e p ≥ min (D p) φ` for every `p`):
`ϖ φ + ((1 − ϖ)/5) Σ_p e_p`. Its largest value over the floors `e` serves is `J(e; ϖ)`, with `F(e)` in place of
`φ`, since `ϖ ≥ 0`. -/
noncomputable def s4J (w φ : ℝ) (e : Fin 5 → ℝ) : ℝ := w * φ + (1 - w) / 5 * ∑ p, e p

/-- The values the program can reach at the weight `ϖ`: over every feasible allocation and every floor it serves. -/
def s4Values (w : ℝ) : Set ℝ :=
  {v | ∃ e φ, s4Feasible e ∧ (∀ p, min (s4D p) φ ≤ e p) ∧ v = s4J w φ e}

/-- Structure A of the instance (below `391/13016`): the worst record excluded, the two best served in full. -/
noncomputable def s4EA : Fin 5 → ℝ := ![4959 / 63125, 0, 259 / 250, 4959 / 63125, 277 / 250]

/-- Structure B: the two best served in full, the other three at the floor `4959/99575 ≈ 0.0498`. -/
noncomputable def s4EB : Fin 5 → ℝ := ![4959 / 99575, 4959 / 99575, 259 / 250, 4959 / 99575, 277 / 250]

/-- Structure B2: only the best served in full, the other four at the floor `147233/1090000 ≈ 0.1351`. -/
noncomputable def s4EB2 : Fin 5 → ℝ :=
  ![147233 / 1090000, 147233 / 1090000, 147233 / 1090000, 147233 / 1090000, 277 / 250]

/-- Structure C: the common cap `1000/4731 ≈ 0.2114`. -/
noncomputable def s4EC : Fin 5 → ℝ := fun _ => 1000 / 4731

/-- (helper) Every feasible allocation with a floor it serves is within the optimum at the five weights
`0`, `391/13016`, `2852/4737`, `2876/4731` and `1`: weak duality for each linear program of the interval
decomposition of the floor, found by `linarith`. -/
theorem s4_bound (e : Fin 5 → ℝ) (φ : ℝ) (hf : s4Feasible e) (hφ : ∀ p, min (s4D p) φ ≤ e p) :
    s4J 0 φ e ≤ 145258 / 315625 ∧ s4J (391 / 13016) φ e ≤ 72629 / 162700 ∧
    s4J (2852 / 4737) φ e ≤ 125831 / 592125 ∧ s4J (2876 / 4731) φ e ≤ 1000 / 4731 ∧ s4J 1 φ e ≤ 1000 / 4731 := by
  obtain ⟨hb, hc⟩ := hf
  have t012 : e 0 + e 1 + e 2 ≤ topSum 3 e := by
    have h := le_topSum 3 e {0, 1, 2} (by decide)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    linarith
  have t013 : e 0 + e 1 + e 3 ≤ topSum 3 e := by
    have h := le_topSum 3 e {0, 1, 3} (by decide)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    linarith
  have t014 : e 0 + e 1 + e 4 ≤ topSum 3 e := by
    have h := le_topSum 3 e {0, 1, 4} (by decide)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    linarith
  have t023 : e 0 + e 2 + e 3 ≤ topSum 3 e := by
    have h := le_topSum 3 e {0, 2, 3} (by decide)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    linarith
  have t024 : e 0 + e 2 + e 4 ≤ topSum 3 e := by
    have h := le_topSum 3 e {0, 2, 4} (by decide)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    linarith
  have t034 : e 0 + e 3 + e 4 ≤ topSum 3 e := by
    have h := le_topSum 3 e {0, 3, 4} (by decide)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    linarith
  have t123 : e 1 + e 2 + e 3 ≤ topSum 3 e := by
    have h := le_topSum 3 e {1, 2, 3} (by decide)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    linarith
  have t124 : e 1 + e 2 + e 4 ≤ topSum 3 e := by
    have h := le_topSum 3 e {1, 2, 4} (by decide)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    linarith
  have t134 : e 1 + e 3 + e 4 ≤ topSum 3 e := by
    have h := le_topSum 3 e {1, 3, 4} (by decide)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    linarith
  have t234 : e 2 + e 3 + e 4 ≤ topSum 3 e := by
    have h := le_topSum 3 e {2, 3, 4} (by decide)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h
    linarith
  have key : ∀ p, (φ ≤ s4D p → φ ≤ e p) ∧ (s4D p ≤ φ → s4D p ≤ e p) := fun p =>
    ⟨fun h => by have := hφ p; rwa [min_eq_right h] at this, fun h => by have := hφ p; rwa [min_eq_left h] at this⟩
  have f0 : (φ ≤ 1287 / 1000 → φ ≤ e 0) ∧ (1287 / 1000 ≤ φ → 1287 / 1000 ≤ e 0) := key 0
  have f1 : (φ ≤ 441 / 1000 → φ ≤ e 1) ∧ (441 / 1000 ≤ φ → 441 / 1000 ≤ e 1) := key 1
  have f2 : (φ ≤ 259 / 250 → φ ≤ e 2) ∧ (259 / 250 ≤ φ → 259 / 250 ≤ e 2) := key 2
  have f3 : (φ ≤ 1413 / 1000 → φ ≤ e 3) ∧ (1413 / 1000 ≤ φ → 1413 / 1000 ≤ e 3) := key 3
  have f4 : (φ ≤ 277 / 250 → φ ≤ e 4) ∧ (277 / 250 ≤ φ → 277 / 250 ≤ e 4) := key 4
  have b0 : 0 ≤ e 0 ∧ e 0 ≤ 1287 / 1000 := hb 0
  have b1 : 0 ≤ e 1 ∧ e 1 ≤ 441 / 1000 := hb 1
  have b2 : 0 ≤ e 2 ∧ e 2 ≤ 259 / 250 := hb 2
  have b3 : 0 ≤ e 3 ∧ e 3 ≤ 1413 / 1000 := hb 3
  have b4 : 0 ≤ e 4 ∧ e 4 ≤ 277 / 250 := hb 4
  have hc' : 249 / 1000 * topSum 3 e + (1121 / 1000 * e 0 + 729 / 500 * e 1 + 16 / 125 * e 2 + 231 / 200 * e 3 +
      61 / 500 * e 4) ≤ 1 := by
    rw [Fin.sum_univ_five] at hc; exact hc
  simp only [s4J, Fin.sum_univ_five]
  clear hφ key hb hc
  rcases le_total φ (441 / 1000) with c0 | c0
  · have g0 := (f0).1 (by linarith)
    have g1 := (f1).1 (by linarith)
    have g2 := (f2).1 (by linarith)
    have g3 := (f3).1 (by linarith)
    have g4 := (f4).1 (by linarith)
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rcases le_total φ (259 / 250) with c1 | c1
    · have g0 := (f0).1 (by linarith)
      have g1 := (f1).2 (by linarith)
      have g2 := (f2).1 (by linarith)
      have g3 := (f3).1 (by linarith)
      have g4 := (f4).1 (by linarith)
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · rcases le_total φ (277 / 250) with c2 | c2
      · have g0 := (f0).1 (by linarith)
        have g1 := (f1).2 (by linarith)
        have g2 := (f2).2 (by linarith)
        have g3 := (f3).1 (by linarith)
        have g4 := (f4).1 (by linarith)
        refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · rcases le_total φ (1287 / 1000) with c3 | c3
        · have g0 := (f0).1 (by linarith)
          have g1 := (f1).2 (by linarith)
          have g2 := (f2).2 (by linarith)
          have g3 := (f3).1 (by linarith)
          have g4 := (f4).2 (by linarith)
          refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
        · rcases le_total φ (1413 / 1000) with c4 | c4
          · have g0 := (f0).2 (by linarith)
            have g1 := (f1).2 (by linarith)
            have g2 := (f2).2 (by linarith)
            have g3 := (f3).1 (by linarith)
            have g4 := (f4).2 (by linarith)
            refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
          · have g0 := (f0).2 (by linarith)
            have g1 := (f1).2 (by linarith)
            have g2 := (f2).2 (by linarith)
            have g3 := (f3).2 (by linarith)
            have g4 := (f4).2 (by linarith)
            refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- (helper) An affine function nonpositive at both ends of an interval is nonpositive on it. -/
theorem s4_interp (α β wl wr w : ℝ) (hlr : wl < wr) (h1 : wl ≤ w) (h2 : w ≤ wr) (hl : α * wl + β ≤ 0)
    (hr : α * wr + β ≤ 0) : α * w + β ≤ 0 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (by linarith : (0 : ℝ) ≤ -(α * wr + β)),
    mul_nonneg (sub_nonneg.2 h2) (by linarith : (0 : ℝ) ≤ -(α * wl + β))]

/-- (helper) A structure that is feasible, serves its floor, and meets the bound at both ends of an interval of
weights is optimal at every weight in it. -/
theorem s4_opt_on (e0 : Fin 5 → ℝ) (F wl wr Vl Vr : ℝ) (hlr : wl < wr) (hfe : s4Feasible e0)
    (hfl : ∀ p, min (s4D p) F ≤ e0 p) (hVl : s4J wl F e0 = Vl) (hVr : s4J wr F e0 = Vr)
    (hb : ∀ e φ, s4Feasible e → (∀ p, min (s4D p) φ ≤ e p) → s4J wl φ e ≤ Vl ∧ s4J wr φ e ≤ Vr) :
    ∀ w, wl ≤ w → w ≤ wr → IsGreatest (s4Values w) (s4J w F e0) := by
  intro w h1 h2
  refine ⟨⟨e0, F, hfe, hfl, rfl⟩, ?_⟩
  rintro v ⟨e, φ, hf, hφ, rfl⟩
  obtain ⟨hl, hr⟩ := hb e φ hf hφ
  have key := s4_interp (φ - (∑ p, e p) / 5 - F + (∑ p, e0 p) / 5) ((∑ p, e p) / 5 - (∑ p, e0 p) / 5) wl wr w
    hlr h1 h2 (by rw [← hVl] at hl; simp only [s4J] at hl; linarith)
    (by rw [← hVr] at hr; simp only [s4J] at hr; linarith)
  simp only [s4J]
  linarith

/-- (helper) Structure A is feasible and serves the floor `0`. -/
theorem s4_feasible_A : s4Feasible s4EA ∧ ∀ p, min (s4D p) 0 ≤ s4EA p := by
  have ht := topSum_le_lp 3 s4EA (4959 / 63125) (by simp)
  simp only [Fin.sum_univ_five] at ht
  norm_num [s4EA] at ht
  refine ⟨⟨fun p => ?_, ?_⟩, fun p => ?_⟩
  · fin_cases p <;> norm_num [s4EA, s4D]
  · have hs : ∑ p, s4U p * s4EA p = 1 - 249 / 1000 * (259 / 250 + 277 / 250 + 4959 / 63125) := by
      norm_num [s4U, s4EA, Fin.sum_univ_five]
    rw [hs, s4C]; simp only [s4EA] at ht ⊢; linarith
  · fin_cases p <;> norm_num [s4EA, s4D]

/-- (helper) Structure B is feasible and serves the floor `4959/99575`. -/
theorem s4_feasible_B : s4Feasible s4EB ∧ ∀ p, min (s4D p) (4959 / 99575) ≤ s4EB p := by
  have ht := topSum_le_lp 3 s4EB (4959 / 99575) (by simp)
  simp only [Fin.sum_univ_five] at ht
  norm_num [s4EB] at ht
  refine ⟨⟨fun p => ?_, ?_⟩, fun p => ?_⟩
  · fin_cases p <;> norm_num [s4EB, s4D]
  · have hs : ∑ p, s4U p * s4EB p = 1 - 249 / 1000 * (259 / 250 + 277 / 250 + 4959 / 99575) := by
      norm_num [s4U, s4EB, Fin.sum_univ_five]
    rw [hs, s4C]; simp only [s4EB] at ht ⊢; linarith
  · fin_cases p <;> norm_num [s4EB, s4D]

/-- (helper) Structure B2 is feasible and serves the floor `147233/1090000`. -/
theorem s4_feasible_B2 : s4Feasible s4EB2 ∧ ∀ p, min (s4D p) (147233 / 1090000) ≤ s4EB2 p := by
  have ht := topSum_le_lp 3 s4EB2 (147233 / 1090000) (by simp)
  simp only [Fin.sum_univ_five] at ht
  norm_num [s4EB2] at ht
  refine ⟨⟨fun p => ?_, ?_⟩, fun p => ?_⟩
  · fin_cases p <;> norm_num [s4EB2, s4D]
  · have hs : ∑ p, s4U p * s4EB2 p = 1 - 249 / 1000 * (277 / 250 + 2 * (147233 / 1090000)) := by
      norm_num [s4U, s4EB2, Fin.sum_univ_five]
    rw [hs, s4C]; simp only [s4EB2] at ht ⊢; linarith
  · fin_cases p <;> norm_num [s4EB2, s4D]

/-- (helper) Structure C is feasible and serves the floor `1000/4731`. -/
theorem s4_feasible_C : s4Feasible s4EC ∧ ∀ p, min (s4D p) (1000 / 4731) ≤ s4EC p := by
  have ht := topSum_le_lp 3 s4EC (1000 / 4731) (by simp)
  simp only [Fin.sum_univ_five] at ht
  norm_num [s4EC] at ht
  refine ⟨⟨fun p => ?_, ?_⟩, fun p => ?_⟩
  · fin_cases p <;> norm_num [s4EC, s4D]
  · have hs : ∑ p, s4U p * s4EC p = 1 - 249 / 1000 * (3 * (1000 / 4731)) := by
      norm_num [s4U, s4EC, Fin.sum_univ_five]
    rw [hs, s4C]; linarith
  · fin_cases p <;> norm_num [s4EC, s4D]

/-- **The checked instance, optimal over every feasible allocation (Section S4, after Proposition S4.2,
examples/tiers_sweep.py).** With `n = 5`, `m = 3`, `c = 249/1000`, allotment `1` and the
records and demands of `s4U` and `s4D`, the largest role-lottery value `ϖ F(e) + ((1 − ϖ)/5) Σ_p e_p` over every
feasible allocation is attained by structure A for `ϖ ∈ [0, 391/13016]`, by B for `ϖ ∈ [391/13016, 2852/4737]`, by B2
for `ϖ ∈ [2852/4737, 2876/4731]` and by the common cap C for `ϖ ∈ [2876/4731, 1]`. The bound for every allocation is
weak duality, for each linear program of the decomposition of the floor between consecutive demands, at the five
weights `0`, `391/13016`, `2852/4737`, `2876/4731` and `1`; between them both sides are affine in `ϖ`. -/
theorem tiers_sweep_optimal :
    (∀ w, 0 ≤ w → w ≤ 391 / 13016 → IsGreatest (s4Values w) (s4J w 0 s4EA)) ∧
    (∀ w, 391 / 13016 ≤ w → w ≤ 2852 / 4737 → IsGreatest (s4Values w) (s4J w (4959 / 99575) s4EB)) ∧
    (∀ w, 2852 / 4737 ≤ w → w ≤ 2876 / 4731 → IsGreatest (s4Values w) (s4J w (147233 / 1090000) s4EB2)) ∧
    (∀ w, 2876 / 4731 ≤ w → w ≤ 1 → IsGreatest (s4Values w) (s4J w (1000 / 4731) s4EC)) := by
  refine ⟨s4_opt_on s4EA 0 0 (391 / 13016) _ _ (by norm_num) s4_feasible_A.1 s4_feasible_A.2 rfl rfl ?_,
    s4_opt_on s4EB _ (391 / 13016) (2852 / 4737) _ _ (by norm_num) s4_feasible_B.1 s4_feasible_B.2 rfl rfl ?_,
    s4_opt_on s4EB2 _ (2852 / 4737) (2876 / 4731) _ _ (by norm_num) s4_feasible_B2.1 s4_feasible_B2.2 rfl rfl ?_,
    s4_opt_on s4EC _ (2876 / 4731) 1 _ _ (by norm_num) s4_feasible_C.1 s4_feasible_C.2 rfl rfl ?_⟩ <;>
  · intro e φ hf hφ
    obtain ⟨h0, h1, h2, h3, h4⟩ := s4_bound e φ hf hφ
    first
    | exact ⟨h0.trans (le_of_eq (by norm_num [s4J, s4EA, Fin.sum_univ_five])),
        h1.trans (le_of_eq (by norm_num [s4J, s4EA, Fin.sum_univ_five]))⟩
    | exact ⟨h1.trans (le_of_eq (by norm_num [s4J, s4EB, Fin.sum_univ_five])),
        h2.trans (le_of_eq (by norm_num [s4J, s4EB, Fin.sum_univ_five]))⟩
    | exact ⟨h2.trans (le_of_eq (by norm_num [s4J, s4EB2, Fin.sum_univ_five])),
        h3.trans (le_of_eq (by norm_num [s4J, s4EB2, Fin.sum_univ_five]))⟩
    | exact ⟨h3.trans (le_of_eq (by norm_num [s4J, s4EC, Fin.sum_univ_five])),
        h4.trans (le_of_eq (by norm_num [s4J, s4EC, Fin.sum_univ_five]))⟩

/-- **The breakpoints and the printed figures (Section S4).** The values of neighboring structures cross exactly at
`391/13016 ≈ 0.0300`, `2852/4737 ≈ 0.6021` and `2876/4731 ≈ 0.6079`; the floors are `0.0498`, `0.1351` and the cap
`0.2114` to four places. -/
theorem tiers_sweep_breakpoints :
    s4J (391 / 13016) 0 s4EA = s4J (391 / 13016) (4959 / 99575) s4EB ∧
    s4J (2852 / 4737) (4959 / 99575) s4EB = s4J (2852 / 4737) (147233 / 1090000) s4EB2 ∧
    s4J (2876 / 4731) (147233 / 1090000) s4EB2 = s4J (2876 / 4731) (1000 / 4731) s4EC ∧
    (2995 / 100000 : ℝ) ≤ 391 / 13016 ∧ (391 / 13016 : ℝ) < 3005 / 100000 ∧
    (60205 / 100000 : ℝ) ≤ 2852 / 4737 ∧ (2852 / 4737 : ℝ) < 60215 / 100000 ∧
    (60785 / 100000 : ℝ) ≤ 2876 / 4731 ∧ (2876 / 4731 : ℝ) < 60795 / 100000 ∧
    (4975 / 100000 : ℝ) ≤ 4959 / 99575 ∧ (4959 / 99575 : ℝ) < 4985 / 100000 ∧
    (13505 / 100000 : ℝ) ≤ 147233 / 1090000 ∧ (147233 / 1090000 : ℝ) < 13515 / 100000 ∧
    (21135 / 100000 : ℝ) ≤ 1000 / 4731 ∧ (1000 / 4731 : ℝ) < 21145 / 100000 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ <;>
  norm_num [s4J, s4EA, s4EB, s4EB2, s4EC, Fin.sum_univ_five]

end Sweep

end Veil.Final
