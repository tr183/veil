/-
veil: W19, stocks of harm, third module (Section 11: Proposition 11.4(f) as restated with a charge per admission for
effects that land late, and Proposition 11.8(3), sites and ages together). PROOFS, 5 December 2026.
The definitions and statements are those of statements/Stock3_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry` and leaving the helper lemmas out. The proofs are checked here: the word-for-word check, a build, the axiom
audit and a replay.
Built on `Veil.Stock2` (release 22): its weights `coupledW` and `coupled_weights` (Proposition 11.4(a)), the example
`coupledAbarEx`, `coupledNEx`, `coupledBEx`, `coupledXEx`, the register `regU`, `regR` of Proposition 11.1(d), the
rise `window_rise_le` of Proposition 11.7 and the moved mix `pooled_moved_sharp` of Proposition 11.8(2) are used, not
restated. Rounds as in `Veil.Stock2`: the step from `t` to `t + 1` admits `e t`; what of step `s`'s admission lands in
step `j` (adds to the stock at `j + 1`) is `L s j`, zero outside the steps `s … s + Δ s`. So an admission of step `s`
seen at round `u` is `u − 1 − s` steps old, and the paper's `C(u − s; Δ_s)` is `delayCharge … (Δ s) (u − 1 − s)` here.
The weighted register of the last sentence of 11.4(f) is release W16's `Veil.Final.coupled_register_keeps_below`.
-/

import Mathlib
import Veil.Stock2

open scoped BigOperators
open Matrix Filter Topology

namespace Veil.Stock3

open Veil.Stock2

/-! ## Proposition 11.4(f): effects that land later, charged per admission -/

section Delay

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The per-admission charge `C_i(k; Δ)` (Proposition 11.4(f)).** The most one unit of exposure admitted `k` steps
before can add to stock `i`, its effects landing over the lags `max(0, k − Δ) … k`:
`Σ_m bbar m · max_{max(0,k−Δ) ≤ j ≤ k} (Abar ^ j) i m`. -/
noncomputable def delayCharge (Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (Δ k : ℕ) (i : ι) : ℝ :=
  ∑ m, bbar m * (Finset.Icc (k - Δ) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k Δ))
    (fun j => (Abar ^ j) i m)

/-- **The gate's bound `P u` (Proposition 11.4(f)).** The start's orbit `Abar ^ u X0bar` plus every admission before
round `u` at its charge: the step `s` admits `e s` with latest landing step `s + Δ s`, and at round `u` it is
`u − 1 − s` steps old. -/
noncomputable def delayBound (Abar : Matrix ι ι ℝ) (bbar X0bar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (u : ℕ) (i : ι) :
    ℝ :=
  ((Abar ^ u) *ᵥ X0bar) i + ∑ s ∈ Finset.range u, e s * delayCharge Abar bbar (Δ s) (u - 1 - s) i

/-- (helper) The path with the rates at their bounds: `Abar ^ t X0bar + Σ_{τ < t} Abar ^ (t − 1 − τ) y τ`. -/
noncomputable def upperPath (Abar : Matrix ι ι ℝ) (X0bar : ι → ℝ) (y : ℕ → ι → ℝ) (t : ℕ) : ι → ℝ :=
  (Abar ^ t) *ᵥ X0bar + ∑ τ ∈ Finset.range t, (Abar ^ (t - 1 - τ)) *ᵥ y τ

/-- (helper) The upper path's step. -/
theorem upperPath_succ (Abar : Matrix ι ι ℝ) (X0bar : ι → ℝ) (y : ℕ → ι → ℝ) (t : ℕ) :
    upperPath Abar X0bar y (t + 1) = Abar *ᵥ upperPath Abar X0bar y t + y t := by
  unfold upperPath
  rw [Finset.sum_range_succ, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum]
  have h : ∀ τ ∈ Finset.range t, Abar ^ (t + 1 - 1 - τ) *ᵥ y τ = Abar *ᵥ (Abar ^ (t - 1 - τ) *ᵥ y τ) := by
    intro τ hτ
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    have := Finset.mem_range.mp hτ
    congr 2
    omega
  rw [Finset.sum_congr rfl h, show t + 1 - 1 - t = 0 by omega, pow_zero, Matrix.one_mulVec]
  abel

/-- (helper) Powers of a nonnegative matrix are nonnegative. -/
theorem pow_nonneg_entry (Abar : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ Abar i j) :
    ∀ k i j, 0 ≤ (Abar ^ k) i j := by
  intro k
  induction k with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)

omit [DecidableEq ι] in
/-- (helper) Monotonicity of a nonnegative matrix acting on vectors. -/
theorem mulVec_mono (A B : Matrix ι ι ℝ) (x z : ι → ℝ) (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ B i j)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ z i) (i : ι) : 0 ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ (B *ᵥ z) i := by
  simp only [Matrix.mulVec, dotProduct]
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hA i j).1 (hx j).1,
    Finset.sum_le_sum fun j _ => ?_⟩
  exact mul_le_mul (hA i j).2 (hx j).2 (hx j).1 (le_trans (hA i j).1 (hA i j).2)

/-- (helper) The upper path in terms of the landings, admission by admission. -/
theorem upperPath_eq_sum (Abar : Matrix ι ι ℝ) (X0bar : ι → ℝ) (y : ℕ → ι → ℝ) (L : ℕ → ℕ → ι → ℝ)
    (hLlow : ∀ s j, j < s → L s j = 0) (hy : ∀ t, y t = ∑ s ∈ Finset.range (t + 1), L s t) (t : ℕ) (i : ι) :
    upperPath Abar X0bar y t i = ((Abar ^ t) *ᵥ X0bar) i
      + ∑ s ∈ Finset.range t, ∑ m, ∑ τ ∈ Finset.range t, (Abar ^ (t - 1 - τ)) i m * L s τ m := by
  unfold upperPath
  rw [Pi.add_apply, Finset.sum_apply]
  congr 1
  have h1 : ∀ τ ∈ Finset.range t, ((Abar ^ (t - 1 - τ)) *ᵥ y τ) i
      = ∑ s ∈ Finset.range t, ∑ m, (Abar ^ (t - 1 - τ)) i m * L s τ m := by
    intro τ hτ
    have hτt := Finset.mem_range.mp hτ
    have hy' : y τ = ∑ s ∈ Finset.range t, L s τ := by
      rw [hy τ]
      refine Finset.sum_subset (fun s hs => by simp at hs ⊢; omega) fun s hs hs' => ?_
      apply hLlow; simp at hs hs'; omega
    rw [hy', Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- (helper) The landings of one admission, component `m`, summed over any first steps, are at most its total. -/
theorem landed_le (L : ℕ → ℕ → ι → ℝ) (Δ : ℕ → ℕ) (e : ℕ → ℝ) (bbar : ι → ℝ) (hL0 : ∀ s j m, 0 ≤ L s j m)
    (hLwin : ∀ s j, (j < s ∨ s + Δ s < j) → L s j = 0)
    (hLsum : ∀ s m, ∑ j ∈ Finset.Icc s (s + Δ s), L s j m ≤ e s * bbar m) (s : ℕ) (m : ι) (n : ℕ) :
    ∑ j ∈ Finset.range n, L s j m ≤ e s * bbar m := by
  have := reg_partial_le (fun s j => L s j m) Δ e (bbar m) s (fun s j => hL0 s j m)
    (fun s j h => by simp [hLwin s j h]) (fun s => by rw [mul_comm]; exact hLsum s m) n
  linarith [mul_comm (bbar m) (e s)]

/-- **The bound tracks the stocks (Proposition 11.4(f)).** Let the stocks follow `X (t + 1) = A t X t + y t` with
`0 ≤ A t ≤ Abar` entrywise and `y t = Σ_{s ≤ t} L s t` what lands in step `t`, where the exposure `e s ≥ 0` admitted
in step `s` lands `L s j ≥ 0` in step `j`, zero outside the steps `s … s + Δ s`, at most `e s · bbar` in all, split
in any way; and let `0 ≤ X 0 ≤ X0bar`. Then `0 ≤ X t ≤ P t` in every round, for every stock, on every path. -/
theorem delay_tracks (A : ℕ → Matrix ι ι ℝ) (Abar : Matrix ι ι ℝ) (bbar X0bar : ι → ℝ)
    (X y : ℕ → ι → ℝ) (L : ℕ → ℕ → ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ)
    (hA : ∀ t i j, 0 ≤ A t i j ∧ A t i j ≤ Abar i j) (hX0 : ∀ i, 0 ≤ X 0 i ∧ X 0 i ≤ X0bar i)
    (hL0 : ∀ s j m, 0 ≤ L s j m) (hLwin : ∀ s j, (j < s ∨ s + Δ s < j) → L s j = 0)
    (hLsum : ∀ s m, ∑ j ∈ Finset.Icc s (s + Δ s), L s j m ≤ e s * bbar m)
    (hy : ∀ t, y t = ∑ s ∈ Finset.range (t + 1), L s t)
    (hstep : ∀ t, X (t + 1) = A t *ᵥ X t + y t) :
    ∀ t i, 0 ≤ X t i ∧ X t i ≤ delayBound Abar bbar X0bar e Δ t i := by
  have hAbar : ∀ i j, 0 ≤ Abar i j := fun i j => le_trans (hA 0 i j).1 (hA 0 i j).2
  have hy0 : ∀ t i, 0 ≤ y t i := by
    intro t i; rw [hy t, Finset.sum_apply]; exact Finset.sum_nonneg fun s _ => hL0 s t i
  -- the path lies below the path with the rates at their bounds
  have hup : ∀ t i, 0 ≤ X t i ∧ X t i ≤ upperPath Abar X0bar y t i := by
    intro t
    induction t with
    | zero =>
      intro i
      simp only [upperPath, pow_zero, Matrix.one_mulVec, Finset.range_zero, Finset.sum_empty, add_zero]
      exact hX0 i
    | succ t ih =>
      intro i
      rw [hstep t, upperPath_succ, Pi.add_apply, Pi.add_apply]
      have := mulVec_mono (A t) Abar (X t) (upperPath Abar X0bar y t) (hA t) ih i
      exact ⟨add_nonneg this.1 (hy0 t i), by linarith [this.2]⟩
  intro t i
  refine ⟨(hup t i).1, le_trans (hup t i).2 ?_⟩
  rw [upperPath_eq_sum Abar X0bar y L (fun s j h => hLwin s j (Or.inl h)) hy t i, delayBound]
  refine add_le_add le_rfl (Finset.sum_le_sum fun s hs => ?_)
  have hst := Finset.mem_range.mp hs
  unfold delayCharge
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  set M := (Finset.Icc (t - 1 - s - Δ s) (t - 1 - s)).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le _ _))
    (fun j => (Abar ^ j) i m) with hM
  have hM0 : 0 ≤ M := le_trans (pow_nonneg_entry Abar hAbar (t - 1 - s) i m)
    (Finset.le_sup' (fun j => (Abar ^ j) i m) (Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩))
  have hterm : ∀ τ ∈ Finset.range t, (Abar ^ (t - 1 - τ)) i m * L s τ m ≤ M * L s τ m := by
    intro τ hτ
    have hτt := Finset.mem_range.mp hτ
    by_cases hw : τ < s ∨ s + Δ s < τ
    · rw [hLwin s τ hw]; simp
    · push Not at hw
      apply mul_le_mul_of_nonneg_right _ (hL0 s τ m)
      exact Finset.le_sup' (fun j => (Abar ^ j) i m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  calc ∑ τ ∈ Finset.range t, (Abar ^ (t - 1 - τ)) i m * L s τ m
      ≤ ∑ τ ∈ Finset.range t, M * L s τ m := Finset.sum_le_sum hterm
    _ = M * ∑ τ ∈ Finset.range t, L s τ m := by rw [Finset.mul_sum]
    _ ≤ M * (e s * bbar m) := mul_le_mul_of_nonneg_left (landed_le L Δ e bbar hL0 hLwin hLsum s m t) hM0
    _ = e s * (bbar m * M) := by ring

/-- **Exactness: the bound is attained (Proposition 11.4(f)).** For any admissions `e s ≥ 0` with latest steps
`s + Δ s`, any round `u` and any stock `i`, there are landings within the windows, landing exactly `e s · bbar` in
all, such that the path from `X 0 = X0bar` with the rates at their bounds, `A t = Abar` in every step, has
`X u i = P u i`. Each admission `s < u` lands each component `m` whole in the step whose lag maximizes
`(Abar ^ j) i m` over its window. -/
theorem delay_attained (Abar : Matrix ι ι ℝ) (bbar X0bar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (u : ℕ) (i : ι)
    (hb : ∀ i, 0 ≤ bbar i) (he : ∀ s, 0 ≤ e s) :
    ∃ L : ℕ → ℕ → ι → ℝ, (∀ s j m, 0 ≤ L s j m) ∧ (∀ s j, (j < s ∨ s + Δ s < j) → L s j = 0) ∧
      (∀ s m, ∑ j ∈ Finset.Icc s (s + Δ s), L s j m = e s * bbar m) ∧
      ∀ X : ℕ → ι → ℝ, X 0 = X0bar →
        (∀ t, X (t + 1) = Abar *ᵥ X t + ∑ s ∈ Finset.range (t + 1), L s t) →
        X u i = delayBound Abar bbar X0bar e Δ u i := by
  have hJ : ∀ s m, ∃ j ∈ Finset.Icc (u - 1 - s - Δ s) (u - 1 - s),
      (Finset.Icc (u - 1 - s - Δ s) (u - 1 - s)).sup'
        (Finset.nonempty_Icc.mpr (Nat.sub_le _ _)) (fun j => (Abar ^ j) i m) = (Abar ^ j) i m :=
    fun s m => Finset.exists_mem_eq_sup' _ _
  choose J hJmem hJeq using hJ
  let L : ℕ → ℕ → ι → ℝ := fun s τ m =>
    if s < u then (if τ = u - 1 - J s m then e s * bbar m else 0) else (if τ = s then e s * bbar m else 0)
  have hwinJ : ∀ s m, s < u → s ≤ u - 1 - J s m ∧ u - 1 - J s m ≤ s + Δ s ∧ u - 1 - J s m < u := by
    intro s m hs
    have := Finset.mem_Icc.mp (hJmem s m)
    omega
  have hL0 : ∀ s j m, 0 ≤ L s j m := by
    intro s j m; simp only [L]; split_ifs <;> first | exact le_refl 0 | exact mul_nonneg (he s) (hb m)
  have hLwin : ∀ s j, (j < s ∨ s + Δ s < j) → L s j = 0 := by
    intro s j hj; funext m; simp only [L, Pi.zero_apply]
    split_ifs with h1 h2 h3
    · have := hwinJ s m h1; omega
    · rfl
    · omega
    · rfl
  refine ⟨L, hL0, hLwin, fun s m => ?_, fun X hX0 hX => ?_⟩
  · simp only [L]
    split_ifs with h1
    · have := hwinJ s m h1
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_Icc.mpr ⟨this.1, this.2.1⟩, ↓reduceIte]
    · rw [Finset.sum_ite_eq']
      simp only [Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right s (Δ s)⟩, ↓reduceIte]
  · have hy : ∀ t, (fun t => ∑ s ∈ Finset.range (t + 1), L s t) t = ∑ s ∈ Finset.range (t + 1), L s t :=
      fun t => rfl
    have hXu : ∀ t, X t = upperPath Abar X0bar (fun t => ∑ s ∈ Finset.range (t + 1), L s t) t := by
      intro t
      induction t with
      | zero => simp [upperPath, hX0]
      | succ t ih => rw [hX t, upperPath_succ, ih]
    rw [hXu u, upperPath_eq_sum Abar X0bar _ L (fun s j h => hLwin s j (Or.inl h)) hy u i, delayBound]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsu := Finset.mem_range.mp hs
    unfold delayCharge
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hw := hwinJ s m hsu
    simp only [L, hsu, ↓reduceIte, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range.mpr hw.2.2, ↓reduceIte]
    rw [hJeq s m]
    have : u - 1 - (u - 1 - J s m) = J s m := by
      have := Finset.mem_Icc.mp (hJmem s m); omega
    rw [this]; ring

/-- **The gate keeps every stock below its threshold (Proposition 11.4(f)).** The record at step `t` is the
admissions up to `t`, `e s` for `s ≤ t`. Let the start's orbit stay below the thresholds, `Abar ^ k X0bar ≤ xstar`
for every `k`, and let every positive admission at step `t` have been made only if, with it counted,
`P u ≤ xstar` for every round `u ≥ t + 1` (a refusal, `e t = 0`, changes nothing). Then `P u ≤ xstar` in every round,
and with the premises of `delay_tracks`, `0 ≤ X t ≤ P t ≤ xstar` on every path. -/
theorem delay_gate_keeps_below (Abar : Matrix ι ι ℝ) (bbar X0bar xstar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ)
    (he : ∀ s, 0 ≤ e s) (horbit : ∀ k i, ((Abar ^ k) *ᵥ X0bar) i ≤ xstar i)
    (hgate : ∀ t, 0 < e t → ∀ u, t + 1 ≤ u → ∀ i,
      delayBound Abar bbar X0bar (fun s => if s ≤ t then e s else 0) Δ u i ≤ xstar i) :
    ∀ u i, delayBound Abar bbar X0bar e Δ u i ≤ xstar i := by
  intro u i
  classical
  set F := (Finset.range u).filter (fun s => 0 < e s) with hF
  by_cases hne : F.Nonempty
  · set t0 := F.max' hne with ht0
    have ht0F : t0 ∈ F := F.max'_mem hne
    have ht0u : t0 < u := Finset.mem_range.mp (Finset.mem_filter.mp ht0F).1
    have hpos : 0 < e t0 := (Finset.mem_filter.mp ht0F).2
    have heq : delayBound Abar bbar X0bar e Δ u i
        = delayBound Abar bbar X0bar (fun s => if s ≤ t0 then e s else 0) Δ u i := by
      unfold delayBound
      congr 1
      refine Finset.sum_congr rfl fun s hs => ?_
      by_cases hst : s ≤ t0
      · simp [hst]
      · have : e s = 0 := by
          by_contra hc
          have hs' : s ∈ F := Finset.mem_filter.mpr ⟨hs, lt_of_le_of_ne (he s) (Ne.symm hc)⟩
          exact hst (F.le_max' s hs')
        simp [hst, this]
    rw [heq]
    exact hgate t0 hpos u (by omega) i
  · have hz : ∀ s ∈ Finset.range u, e s = 0 := by
      intro s hs
      by_contra hc
      exact hne ⟨s, Finset.mem_filter.mpr ⟨hs, lt_of_le_of_ne (he s) (Ne.symm hc)⟩⟩
    unfold delayBound
    rw [Finset.sum_eq_zero fun s hs => by rw [hz s hs, zero_mul], add_zero]
    exact horbit u i

/-- **The gate of Proposition 11.4(f) on every path.** With the premises of `delay_tracks` and of
`delay_gate_keeps_below`: `0 ≤ X t i ≤ P t i ≤ xstar i` in every round, for every stock. -/
theorem delay_gate_path (A : ℕ → Matrix ι ι ℝ) (Abar : Matrix ι ι ℝ) (bbar X0bar xstar : ι → ℝ)
    (X y : ℕ → ι → ℝ) (L : ℕ → ℕ → ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ)
    (hA : ∀ t i j, 0 ≤ A t i j ∧ A t i j ≤ Abar i j) (he : ∀ s, 0 ≤ e s)
    (hX0 : ∀ i, 0 ≤ X 0 i ∧ X 0 i ≤ X0bar i)
    (hL0 : ∀ s j m, 0 ≤ L s j m) (hLwin : ∀ s j, (j < s ∨ s + Δ s < j) → L s j = 0)
    (hLsum : ∀ s m, ∑ j ∈ Finset.Icc s (s + Δ s), L s j m ≤ e s * bbar m)
    (hy : ∀ t, y t = ∑ s ∈ Finset.range (t + 1), L s t)
    (hstep : ∀ t, X (t + 1) = A t *ᵥ X t + y t)
    (horbit : ∀ k i, ((Abar ^ k) *ᵥ X0bar) i ≤ xstar i)
    (hgate : ∀ t, 0 < e t → ∀ u, t + 1 ≤ u → ∀ i,
      delayBound Abar bbar X0bar (fun s => if s ≤ t then e s else 0) Δ u i ≤ xstar i) :
    ∀ t i, 0 ≤ X t i ∧ X t i ≤ delayBound Abar bbar X0bar e Δ t i ∧
      delayBound Abar bbar X0bar e Δ t i ≤ xstar i := by
  intro t i
  have h1 := delay_tracks A Abar bbar X0bar X y L e Δ hA hX0 hL0 hLwin hLsum hy hstep t i
  exact ⟨h1.1, h1.2, delay_gate_keeps_below Abar bbar X0bar xstar e Δ he horbit hgate t i⟩

/-- **A refusal is forced (Proposition 11.4(f)).** If the record `e` (with the round's exposure counted) has
`P u i > xstar i` for some round `u`, then some path within the bounds takes stock `i` above its threshold in round
`u`: the start at `X0bar`, the rates at their bounds, and landings within the windows. So a gate that is sound for
every path when the start is known only to lie below `X0bar` refuses exactly what this gate refuses. -/
theorem delay_refusal_forced (Abar : Matrix ι ι ℝ) (bbar X0bar xstar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ)
    (u : ℕ) (i : ι) (hb : ∀ i, 0 ≤ bbar i) (he : ∀ s, 0 ≤ e s)
    (hover : xstar i < delayBound Abar bbar X0bar e Δ u i) :
    ∃ L : ℕ → ℕ → ι → ℝ, (∀ s j m, 0 ≤ L s j m) ∧ (∀ s j, (j < s ∨ s + Δ s < j) → L s j = 0) ∧
      (∀ s m, ∑ j ∈ Finset.Icc s (s + Δ s), L s j m = e s * bbar m) ∧
      ∀ X : ℕ → ι → ℝ, X 0 = X0bar →
        (∀ t, X (t + 1) = Abar *ᵥ X t + ∑ s ∈ Finset.range (t + 1), L s t) → xstar i < X u i := by
  obtain ⟨L, h0, hw, hs, hX⟩ := delay_attained Abar bbar X0bar e Δ u i hb he
  exact ⟨L, h0, hw, hs, fun X hX0 hXs => by rw [hX X hX0 hXs]; exact hover⟩

/-! ### The finite check -/

/-- (helper) `w' Abar ^ k ≤ (1 − ρ) ^ k w'` column by column. -/
theorem weights_pow (N Abar : Matrix ι ι ℝ) (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j)
    (hinv : N * (1 - Abar) = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρw : ∀ j, ρ * coupledW N j ≤ 1) :
    ∀ k m, ∑ i, coupledW N i * (Abar ^ k) i m ≤ (1 - ρ) ^ k * coupledW N m := by
  have hw := coupled_weights N Abar hN hA hinv ρ hρw
  intro k
  induction k with
  | zero =>
    intro m
    simp [Matrix.one_apply]
  | succ k ih =>
    intro m
    have hρ1 : ρ ≤ 1 := by nlinarith [hw.1 m, hρw m]
    have hpk : 0 ≤ (1 - ρ) ^ k := pow_nonneg (by linarith) k
    calc ∑ i, coupledW N i * (Abar ^ (k + 1)) i m
        = ∑ l, (∑ i, coupledW N i * (Abar ^ k) i l) * Abar l m := by
          simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ l, ((1 - ρ) ^ k * coupledW N l) * Abar l m :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (ih l) (hA l m)
      _ = (1 - ρ) ^ k * ∑ l, coupledW N l * Abar l m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ (1 - ρ) ^ k * ((1 - ρ) * coupledW N m) := mul_le_mul_of_nonneg_left (hw.2.2 m) hpk
      _ = (1 - ρ) ^ (k + 1) * coupledW N m := by ring

/-- (helper) Every charge is nonnegative. -/
theorem delayCharge_nonneg (Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (hA : ∀ i j, 0 ≤ Abar i j)
    (hb : ∀ i, 0 ≤ bbar i) (Δ k : ℕ) (i : ι) : 0 ≤ delayCharge Abar bbar Δ k i := by
  unfold delayCharge
  refine Finset.sum_nonneg fun m _ => mul_nonneg (hb m) ?_
  exact le_trans (pow_nonneg_entry Abar hA k i m)
    (Finset.le_sup' (fun j => (Abar ^ j) i m) (Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩))

/-- (helper) Every entry of the bound is nonnegative. -/
theorem delayBound_nonneg (Abar : Matrix ι ι ℝ) (bbar X0bar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ)
    (hA : ∀ i j, 0 ≤ Abar i j) (hb : ∀ i, 0 ≤ bbar i) (hX : ∀ i, 0 ≤ X0bar i) (he : ∀ s, 0 ≤ e s)
    (u : ℕ) (i : ι) : 0 ≤ delayBound Abar bbar X0bar e Δ u i := by
  unfold delayBound
  refine add_nonneg ?_ (Finset.sum_nonneg fun s _ => mul_nonneg (he s) (delayCharge_nonneg Abar bbar hA hb _ _ i))
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun m _ => mul_nonneg (pow_nonneg_entry Abar hA u i m) (hX m)

/-- (helper) A maximum of nonnegative terms is at most their sum: `C_i(k; Δ) ≤ Σ_{j} (Abar ^ j bbar)_i` over the
window. -/
theorem delayCharge_le_sum (Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (hA : ∀ i j, 0 ≤ Abar i j)
    (hb : ∀ i, 0 ≤ bbar i) (Δ k : ℕ) (i : ι) :
    delayCharge Abar bbar Δ k i ≤ ∑ j ∈ Finset.Icc (k - Δ) k, ((Abar ^ j) *ᵥ bbar) i := by
  unfold delayCharge
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [mul_comm (bbar m), ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (hb m)
  refine Finset.sup'_le _ _ fun j hj => ?_
  exact Finset.single_le_sum (f := fun j => (Abar ^ j) i m) (fun j _ => pow_nonneg_entry Abar hA j i m) hj

/-- (helper) The weighted charge decays: `w' C(k; Δ) ≤ (Δ + 1) (1 − ρ) ^ (k − Δ) (w' bbar)`. -/
theorem delayCharge_weighted (N Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (hN : ∀ i j, 0 ≤ N i j)
    (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) (Δ k : ℕ) :
    ∑ i, coupledW N i * delayCharge Abar bbar Δ k i
      ≤ ((Δ : ℝ) + 1) * (1 - ρ) ^ (k - Δ) * ∑ i, coupledW N i * bbar i := by
  have hw := coupled_weights N Abar hN hA hinv ρ hρw
  have hw0 : ∀ i, 0 ≤ coupledW N i := fun i => le_trans zero_le_one (hw.1 i)
  have hWb : 0 ≤ ∑ i, coupledW N i * bbar i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hb i)
  by_cases hι : Nonempty ι
  swap
  · have := not_nonempty_iff.mp hι
    simp [Finset.univ_eq_empty]
  obtain ⟨m0⟩ := hι
  have hρ1 : ρ ≤ 1 := by nlinarith [hw.1 m0, hρw m0]
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  have hpow := weights_pow N Abar hN hA hinv ρ hρ0 hρw
  calc ∑ i, coupledW N i * delayCharge Abar bbar Δ k i
      ≤ ∑ i, coupledW N i * ∑ j ∈ Finset.Icc (k - Δ) k, ((Abar ^ j) *ᵥ bbar) i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (delayCharge_le_sum Abar bbar hA hb Δ k i) (hw0 i)
    _ = ∑ j ∈ Finset.Icc (k - Δ) k, ∑ m, (∑ i, coupledW N i * (Abar ^ j) i m) * bbar m := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j ∈ Finset.Icc (k - Δ) k, ∑ m, ((1 - ρ) ^ j * coupledW N m) * bbar m :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hpow j m) (hb m)
    _ = ∑ j ∈ Finset.Icc (k - Δ) k, (1 - ρ) ^ j * ∑ m, coupledW N m * bbar m := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ ∑ j ∈ Finset.Icc (k - Δ) k, (1 - ρ) ^ (k - Δ) * ∑ m, coupledW N m * bbar m := by
        refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ hWb
        exact pow_le_pow_of_le_one h1ρ (by linarith) (Finset.mem_Icc.mp hj).1
    _ = ((Finset.Icc (k - Δ) k).card : ℝ) * ((1 - ρ) ^ (k - Δ) * ∑ m, coupledW N m * bbar m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Δ : ℝ) + 1) * ((1 - ρ) ^ (k - Δ) * ∑ m, coupledW N m * bbar m) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg h1ρ _) hWb)
        rw [Nat.card_Icc]
        have : k + 1 - (k - Δ) ≤ Δ + 1 := by omega
        exact_mod_cast this
    _ = ((Δ : ℝ) + 1) * (1 - ρ) ^ (k - Δ) * ∑ i, coupledW N i * bbar i := by ring

/-- **The tail bound that makes the check finite (Proposition 11.4(f)).** With `N (1 − Abar) = 1`, `N, Abar ≥ 0`,
`0 ≤ ρ`, `ρ · w j ≤ 1` (as `ρ = 1 / max_i w_i`), `bbar, X0bar ≥ 0` and admissions `e s ≥ 0`:
`w' P u ≤ (1 − ρ) ^ u w' X0bar + Σ_{s < u} (Δ s + 1) (1 − ρ) ^ (u − 1 − s − Δ s) (w' bbar) e s`, the exponent cut at
`0` (natural subtraction), so the bound holds in every round, and once `u ≥ s + Δ s + 1` for every admission it is
the paper's. -/
theorem delay_tail (N Abar : Matrix ι ι ℝ) (bbar X0bar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (ρ : ℝ) (u : ℕ)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 ≤ ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) (hX : ∀ i, 0 ≤ X0bar i) (he : ∀ s, 0 ≤ e s) :
    ∑ i, coupledW N i * delayBound Abar bbar X0bar e Δ u i
      ≤ (1 - ρ) ^ u * ∑ i, coupledW N i * X0bar i
        + ∑ s ∈ Finset.range u, ((Δ s : ℝ) + 1) * (1 - ρ) ^ (u - 1 - s - Δ s)
            * (∑ i, coupledW N i * bbar i) * e s := by
  have hpow := weights_pow N Abar hN hA hinv ρ hρ0 hρw
  unfold delayBound
  simp only [mul_add, Finset.sum_add_distrib]
  apply add_le_add
  · calc ∑ i, coupledW N i * ((Abar ^ u) *ᵥ X0bar) i
        = ∑ m, (∑ i, coupledW N i * (Abar ^ u) i m) * X0bar m := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ m, ((1 - ρ) ^ u * coupledW N m) * X0bar m :=
          Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hpow u m) (hX m)
      _ = (1 - ρ) ^ u * ∑ i, coupledW N i * X0bar i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s _ => ?_
    have := delayCharge_weighted N Abar bbar hN hA hinv ρ hρ0 hρw hb (Δ s) (u - 1 - s)
    calc ∑ i, coupledW N i * (e s * delayCharge Abar bbar (Δ s) (u - 1 - s) i)
        = e s * ∑ i, coupledW N i * delayCharge Abar bbar (Δ s) (u - 1 - s) i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ e s * (((Δ s : ℝ) + 1) * (1 - ρ) ^ (u - 1 - s - Δ s) * ∑ i, coupledW N i * bbar i) :=
          mul_le_mul_of_nonneg_left this (he s)
      _ = ((Δ s : ℝ) + 1) * (1 - ρ) ^ (u - 1 - s - Δ s) * (∑ i, coupledW N i * bbar i) * e s := by ring
      _ = (∑ i, ((Δ s : ℝ) + 1) * (1 - ρ) ^ (u - 1 - s - Δ s) * (coupledW N i * bbar i)) * e s := by
          rw [Finset.mul_sum]

/-- The right side of `delay_tail`: the weighted bound on `P u` that the check compares with `ystar`. -/
noncomputable def delayTail (N : Matrix ι ι ℝ) (bbar X0bar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (ρ : ℝ) (u : ℕ) : ℝ :=
  (1 - ρ) ^ u * ∑ i, coupledW N i * X0bar i
    + ∑ s ∈ Finset.range u, ((Δ s : ℝ) + 1) * (1 - ρ) ^ (u - 1 - s - Δ s) * (∑ i, coupledW N i * bbar i) * e s

/-- **The check is finite (Proposition 11.4(f)).** Let the record hold admissions before step `n` only. Once the
tail bound is at most `ystar` (with `ystar ≤ w i · xstar i` for every `i`, as `ystar = min_i w_i x*_i` is) at some
round `u0 ≥ n`, every later round `u ≥ u0` has `P u ≤ xstar`: no round after the first at which the bound is at most
`ystar` need be checked. -/
theorem delay_check_finite (N Abar : Matrix ι ι ℝ) (bbar X0bar xstar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ)
    (ρ ystar : ℝ) (n u0 : ℕ)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 ≤ ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) (hX : ∀ i, 0 ≤ X0bar i) (he : ∀ s, 0 ≤ e s)
    (hrec : ∀ s, n ≤ s → e s = 0) (hn : n ≤ u0) (htail : delayTail N bbar X0bar e Δ ρ u0 ≤ ystar)
    (hys : ∀ i, ystar ≤ coupledW N i * xstar i) :
    ∀ u, u0 ≤ u → ∀ i, delayBound Abar bbar X0bar e Δ u i ≤ xstar i := by
  intro u hu i
  have hw := coupled_weights N Abar hN hA hinv ρ hρw
  have hw0 : ∀ i, 0 ≤ coupledW N i := fun i => le_trans zero_le_one (hw.1 i)
  have hρ1 : ρ ≤ 1 := by nlinarith [hw.1 i, hρw i]
  have h1ρ : 0 ≤ 1 - ρ := by linarith
  have hWb : 0 ≤ ∑ i, coupledW N i * bbar i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hb i)
  have hWX : 0 ≤ ∑ i, coupledW N i * X0bar i := Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (hX i)
  -- the tail bound does not rise after the record ends
  have hmono : delayTail N bbar X0bar e Δ ρ u ≤ delayTail N bbar X0bar e Δ ρ u0 := by
    unfold delayTail
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h1ρ (by linarith) hu) hWX
    · have hsplit : ∑ s ∈ Finset.range u, ((Δ s : ℝ) + 1) * (1 - ρ) ^ (u - 1 - s - Δ s)
            * (∑ i, coupledW N i * bbar i) * e s
          = ∑ s ∈ Finset.range u0, ((Δ s : ℝ) + 1) * (1 - ρ) ^ (u - 1 - s - Δ s)
            * (∑ i, coupledW N i * bbar i) * e s := by
        symm
        refine Finset.sum_subset (fun s hs => by simp at hs ⊢; omega) fun s hs hs' => ?_
        rw [hrec s (by simp at hs'; omega), mul_zero]
      rw [hsplit]
      refine Finset.sum_le_sum fun s hs => ?_
      have hsn : s < u0 := Finset.mem_range.mp hs
      apply mul_le_mul_of_nonneg_right _ (he s)
      apply mul_le_mul_of_nonneg_right _ hWb
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_of_le_one h1ρ (by linarith) (by omega)
  have hP := delay_tail N Abar bbar X0bar e Δ ρ u hN hA hinv hρ0 hρw hb hX he
  have hsingle : coupledW N i * delayBound Abar bbar X0bar e Δ u i
      ≤ ∑ l, coupledW N l * delayBound Abar bbar X0bar e Δ u l :=
    Finset.single_le_sum (f := fun l => coupledW N l * delayBound Abar bbar X0bar e Δ u l)
      (fun l _ => mul_nonneg (hw0 l) (delayBound_nonneg Abar bbar X0bar e Δ hA hb hX he u l)) (Finset.mem_univ i)
  have hfin : coupledW N i * delayBound Abar bbar X0bar e Δ u i ≤ coupledW N i * xstar i := by
    have : delayTail N bbar X0bar e Δ ρ u = (1 - ρ) ^ u * ∑ i, coupledW N i * X0bar i
        + ∑ s ∈ Finset.range u, ((Δ s : ℝ) + 1) * (1 - ρ) ^ (u - 1 - s - Δ s)
            * (∑ i, coupledW N i * bbar i) * e s := rfl
    linarith [hys i]
  exact le_of_mul_le_mul_left hfin (lt_of_lt_of_le zero_lt_one (hw.1 i))

omit [DecidableEq ι] in
/-- **The check ends (Proposition 11.4(f)).** With `ρ > 0`, a record of admissions before step `n` and `ystar > 0`,
the tail bound falls below `ystar` at some round `u0 ≥ n`; with `delay_check_finite`, the gate's check over every
later round is a check over the rounds before `u0`. -/
theorem delay_check_ends (N : Matrix ι ι ℝ) (bbar X0bar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (ρ ystar : ℝ) (n : ℕ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hrec : ∀ s, n ≤ s → e s = 0) (hy : 0 < ystar) :
    ∃ u0, n ≤ u0 ∧ delayTail N bbar X0bar e Δ ρ u0 ≤ ystar := by
  have h1 : 0 ≤ 1 - ρ := by linarith
  have h2 : 1 - ρ < 1 := by linarith
  set g : ℕ → ℝ := fun u => (1 - ρ) ^ u * ∑ i, coupledW N i * X0bar i
    + ∑ s ∈ Finset.range n, ((Δ s : ℝ) + 1) * (1 - ρ) ^ (u - 1 - s - Δ s) * (∑ i, coupledW N i * bbar i) * e s
  have hg : Tendsto g atTop (𝓝 0) := by
    have hp : Tendsto (fun u : ℕ => (1 - ρ) ^ u) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one h1 h2
    have ht : ∀ s ∈ Finset.range n, Tendsto (fun u => ((Δ s : ℝ) + 1) * (1 - ρ) ^ (u - 1 - s - Δ s)
        * (∑ i, coupledW N i * bbar i) * e s) atTop (𝓝 0) := by
      intro s _
      have hf : Tendsto (fun u : ℕ => u - 1 - s - Δ s) atTop atTop :=
        tendsto_sub_atTop_nat _ |>.comp (tendsto_sub_atTop_nat _ |>.comp (tendsto_sub_atTop_nat 1))
      have := (hp.comp hf).const_mul ((Δ s : ℝ) + 1)
      have := (this.mul_const (∑ i, coupledW N i * bbar i)).mul_const (e s)
      simpa [Function.comp] using this
    have := (hp.mul_const (∑ i, coupledW N i * X0bar i)).add (tendsto_finsetSum (Finset.range n) ht)
    simpa using this
  have hev := (hg.eventually (gt_mem_nhds hy)).and (eventually_ge_atTop n)
  obtain ⟨u0, hu0, hn⟩ := hev.exists
  refine ⟨u0, hn, le_of_lt ?_⟩
  have : delayTail N bbar X0bar e Δ ρ u0 = g u0 := by
    unfold delayTail
    simp only [g]
    congr 1
    symm
    refine Finset.sum_subset (fun s hs => by simp at hs ⊢; omega) fun s hs hs' => ?_
    rw [hrec s (by simp at hs'; omega), mul_zero]
  rw [this]; exact hu0

/-! ### A constant exposure from empty -/

/-- **`G_i(D) = Σ_{k ≥ 0} C_i(k; D)` (Proposition 11.4(f)).** -/
noncomputable def delayG (Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (D : ℕ) (i : ι) : ℝ :=
  ∑' k, delayCharge Abar bbar D k i

/-- **Every `G_i(D)` is finite (Proposition 11.4(f)).** With `ρ > 0` and the premises of (a), the charges are
summable. -/
theorem delayCharge_summable (N Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (ρ : ℝ) (D : ℕ) (i : ι)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) :
    Summable (fun k => delayCharge Abar bbar D k i) := by
  have hw := coupled_weights N Abar hN hA hinv ρ hρw
  have hw0 : ∀ i, 0 ≤ coupledW N i := fun i => le_trans zero_le_one (hw.1 i)
  have hρ1 : ρ ≤ 1 := by nlinarith [hw.1 i, hρw i]
  have hgeo : Summable (fun k : ℕ => ((D : ℝ) + 1) * (1 - ρ) ^ (k - D) * ∑ l, coupledW N l * bbar l) := by
    apply Summable.mul_right
    apply Summable.mul_left
    rw [← summable_nat_add_iff D]
    simpa using summable_geometric_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - ρ) (by linarith : 1 - ρ < 1)
  refine Summable.of_nonneg_of_le (fun k => delayCharge_nonneg Abar bbar hA hb D k i) (fun k => ?_) hgeo
  have h1 := delayCharge_weighted N Abar bbar hN hA hinv ρ hρ0.le hρw hb D k
  have h2 : coupledW N i * delayCharge Abar bbar D k i ≤ ∑ l, coupledW N l * delayCharge Abar bbar D k l :=
    Finset.single_le_sum (f := fun l => coupledW N l * delayCharge Abar bbar D k l)
      (fun l _ => mul_nonneg (hw0 l) (delayCharge_nonneg Abar bbar hA hb D k l)) (Finset.mem_univ i)
  have h3 : delayCharge Abar bbar D k i ≤ coupledW N i * delayCharge Abar bbar D k i :=
    le_mul_of_one_le_left (delayCharge_nonneg Abar bbar hA hb D k i) (hw.1 i)
  linarith

/-- (helper) From empty with every delay `D`, the bound is the admissions at their charges. -/
theorem delayBound_empty (Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (e : ℕ → ℝ) (D u : ℕ) (i : ι) :
    delayBound Abar bbar 0 e (fun _ => D) u i
      = ∑ s ∈ Finset.range u, e s * delayCharge Abar bbar D (u - 1 - s) i := by
  simp [delayBound]

/-- **A constant exposure from empty is admitted forever when `e G(D) ≤ xstar` (Proposition 11.4(f)).** From
`X0bar = 0` with every delay `D`, if `e · G_i(D) ≤ xstar i` for every stock, then any record of admissions
`0 ≤ e' s ≤ e` (in particular the constant `e` admitted in steps `0 … t`, for every `t`) has `P u ≤ xstar` in every
round: the gate never refuses `e`. -/
theorem delay_constant_admitted (N Abar : Matrix ι ι ℝ) (bbar xstar : ι → ℝ) (e ρ : ℝ) (D : ℕ)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) (he : 0 ≤ e)
    (hG : ∀ i, e * delayG Abar bbar D i ≤ xstar i) (e' : ℕ → ℝ) (he' : ∀ s, 0 ≤ e' s ∧ e' s ≤ e) :
    ∀ u i, delayBound Abar bbar 0 e' (fun _ => D) u i ≤ xstar i := by
  intro u i
  rw [delayBound_empty]
  have hC := fun k => delayCharge_nonneg Abar bbar hA hb D k i
  calc ∑ s ∈ Finset.range u, e' s * delayCharge Abar bbar D (u - 1 - s) i
      ≤ ∑ s ∈ Finset.range u, e * delayCharge Abar bbar D (u - 1 - s) i :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (he' s).2 (hC _)
    _ = e * ∑ k ∈ Finset.range u, delayCharge Abar bbar D k i := by
        rw [← Finset.mul_sum, Finset.sum_range_reflect (fun k => delayCharge Abar bbar D k i) u]
    _ ≤ e * delayG Abar bbar D i :=
        mul_le_mul_of_nonneg_left
          ((delayCharge_summable N Abar bbar ρ D i hN hA hinv hρ0 hρw hb).sum_le_tsum _ fun k _ => hC k) he
    _ ≤ xstar i := hG i

/-- **Admitted forever exactly when `e G(D) ≤ xstar` (Proposition 11.4(f)).** From `X0bar = 0` with every delay
`D`, the gate admits a constant `e ≥ 0` in every round — with the constant admitted in steps `0 … t` counted,
`P u ≤ xstar` for every `t` and `u` — exactly when `e · G_i(D) ≤ xstar i` for every stock `i`. -/
theorem delay_constant_iff (N Abar : Matrix ι ι ℝ) (bbar xstar : ι → ℝ) (e ρ : ℝ) (D : ℕ)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) (he : 0 ≤ e) :
    (∀ t u i, delayBound Abar bbar 0 (fun s => if s ≤ t then e else 0) (fun _ => D) u i ≤ xstar i) ↔
      ∀ i, e * delayG Abar bbar D i ≤ xstar i := by
  constructor
  · intro h i
    by_contra hc
    push Not at hc
    have hs := (delayCharge_summable N Abar bbar ρ D i hN hA hinv hρ0 hρw hb).hasSum.tendsto_sum_nat
    have hl := hs.const_mul e
    obtain ⟨K, hK⟩ := (hl.eventually (lt_mem_nhds hc)).exists
    have := h (K - 1) K i
    rw [delayBound_empty] at this
    have heq : ∑ s ∈ Finset.range K, (if s ≤ K - 1 then e else 0) * delayCharge Abar bbar D (K - 1 - s) i
        = e * ∑ k ∈ Finset.range K, delayCharge Abar bbar D k i := by
      rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun k => e * delayCharge Abar bbar D k i) K]
      refine Finset.sum_congr rfl fun s hs => ?_
      have : s ≤ K - 1 := by have := Finset.mem_range.mp hs; omega
      simp [this]
    linarith
  · intro hG t
    exact delay_constant_admitted N Abar bbar xstar e ρ D hN hA hinv hρ0 hρw hb he hG _ fun s => by
      split_ifs <;> simp [he]

/-- **No sound gate admits more (Proposition 11.4(f)).** If `e · G_i(D) > xstar i` for some stock `i`, there are a
round `K` and landings within the windows of delay `D` (each of the admissions of `e` in steps `0 … K − 1` landing
`e · bbar` in all) such that the path from empty with the rates at their bounds takes stock `i` above its threshold
in round `K`. So any gate that is sound for every path within the bounds refuses `e` by round `K`. -/
theorem delay_no_sound_gate (N Abar : Matrix ι ι ℝ) (bbar xstar : ι → ℝ) (e ρ : ℝ) (D : ℕ) (i : ι)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) (he : 0 ≤ e)
    (hover : xstar i < e * delayG Abar bbar D i) :
    ∃ (K : ℕ) (L : ℕ → ℕ → ι → ℝ), (∀ s j m, 0 ≤ L s j m) ∧ (∀ s j, (j < s ∨ s + D < j) → L s j = 0) ∧
      (∀ s m, ∑ j ∈ Finset.Icc s (s + D), L s j m = (if s < K then e else 0) * bbar m) ∧
      ∀ X : ℕ → ι → ℝ, X 0 = 0 →
        (∀ t, X (t + 1) = Abar *ᵥ X t + ∑ s ∈ Finset.range (t + 1), L s t) → xstar i < X K i := by
  have hs := (delayCharge_summable N Abar bbar ρ D i hN hA hinv hρ0 hρw hb).hasSum.tendsto_sum_nat
  obtain ⟨K, hK⟩ := ((hs.const_mul e).eventually (lt_mem_nhds hover)).exists
  have hover' : xstar i < delayBound Abar bbar 0 (fun s => if s < K then e else 0) (fun _ => D) K i := by
    rw [delayBound_empty]
    have heq : ∑ s ∈ Finset.range K, (if s < K then e else 0) * delayCharge Abar bbar D (K - 1 - s) i
        = e * ∑ k ∈ Finset.range K, delayCharge Abar bbar D k i := by
      rw [Finset.mul_sum, ← Finset.sum_range_reflect (fun k => e * delayCharge Abar bbar D k i) K]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp [Finset.mem_range.mp hs]
    rw [heq]; exact hK
  obtain ⟨L, h0, hw, hsum, hX⟩ := delay_refusal_forced Abar bbar 0 xstar (fun s => if s < K then e else 0)
    (fun _ => D) K i hb (fun s => by split_ifs <;> simp [he]) hover'
  exact ⟨K, L, h0, hw, hsum, hX⟩

/-- (helper) `Σ_k Abar ^ k v = N v` entrywise, for `v ≥ 0`, with `N (1 − Abar) = 1` and `ρ > 0`. -/
theorem pow_mulVec_hasSum (N Abar : Matrix ι ι ℝ) (v : ι → ℝ) (ρ : ℝ) (i : ι)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hv : ∀ i, 0 ≤ v i) :
    HasSum (fun k => ((Abar ^ k) *ᵥ v) i) ((N *ᵥ v) i) := by
  have hw := coupled_weights N Abar hN hA hinv ρ hρw
  have hρ1 : ρ ≤ 1 := by nlinarith [hw.1 i, hρw i]
  have hpow := weights_pow N Abar hN hA hinv ρ hρ0.le hρw
  have hNA : (1 - Abar) * N = 1 := mul_eq_one_comm.mp hinv
  have hpart : ∀ t, ∑ k ∈ Finset.range t, Abar ^ k = N - Abar ^ t * N := by
    intro t
    have h := geom_sum_mul_neg Abar t
    calc ∑ k ∈ Finset.range t, Abar ^ k = (∑ k ∈ Finset.range t, Abar ^ k) * ((1 - Abar) * N) := by
          rw [hNA, Matrix.mul_one]
      _ = (1 - Abar ^ t) * N := by rw [← Matrix.mul_assoc, h]
      _ = N - Abar ^ t * N := by rw [Matrix.sub_mul, Matrix.one_mul]
  have hz : ∀ m, 0 ≤ (N *ᵥ v) m := fun m => by
    simp only [Matrix.mulVec, dotProduct]; exact Finset.sum_nonneg fun l _ => mul_nonneg (hN m l) (hv l)
  have hent : ∀ t m, (Abar ^ t) i m ≤ (1 - ρ) ^ t * coupledW N m := by
    intro t m
    have h1 : (Abar ^ t) i m ≤ coupledW N i * (Abar ^ t) i m :=
      le_mul_of_one_le_left (pow_nonneg_entry Abar hA t i m) (hw.1 i)
    have h2 : coupledW N i * (Abar ^ t) i m ≤ ∑ l, coupledW N l * (Abar ^ t) l m :=
      Finset.single_le_sum (f := fun l => coupledW N l * (Abar ^ t) l m)
        (fun l _ => mul_nonneg (le_trans zero_le_one (hw.1 l)) (pow_nonneg_entry Abar hA t l m)) (Finset.mem_univ i)
    linarith [hpow t m]
  have htend : Tendsto (fun t => ((Abar ^ t) *ᵥ (N *ᵥ v)) i) atTop (𝓝 0) := by
    have hb : Tendsto (fun t : ℕ => (1 - ρ) ^ t * ∑ m, coupledW N m * (N *ᵥ v) m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : (0 : ℝ) ≤ 1 - ρ)
        (by linarith : 1 - ρ < 1)).mul_const (∑ m, coupledW N m * (N *ᵥ v) m)
    refine squeeze_zero (fun t => ?_) (fun t => ?_) hb
    · simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun m _ => mul_nonneg (pow_nonneg_entry Abar hA t i m) (hz m)
    · calc ((Abar ^ t) *ᵥ (N *ᵥ v)) i = ∑ m, (Abar ^ t) i m * (N *ᵥ v) m := rfl
        _ ≤ ∑ m, ((1 - ρ) ^ t * coupledW N m) * (N *ᵥ v) m :=
            Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hent t m) (hz m)
        _ = (1 - ρ) ^ t * ∑ m, coupledW N m * (N *ᵥ v) m := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun m _ => mul_nonneg (pow_nonneg_entry Abar hA k i m) (hv m))]
  have : ∀ t, ∑ k ∈ Finset.range t, ((Abar ^ k) *ᵥ v) i = (N *ᵥ v) i - ((Abar ^ t) *ᵥ (N *ᵥ v)) i := by
    intro t
    rw [← Finset.sum_apply, ← Matrix.sum_mulVec, hpart t, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
    rfl
  simp only [this]
  simpa using (tendsto_const_nhds (x := (N *ᵥ v) i)).sub htend

/-- **With no delay the charge is the orbit of (d) (Proposition 11.4(f)).** `C(k; 0) = Abar ^ k bbar`, so `P u` is
the orbit checked in (d), and `G(0) = N bbar`, the bound of (b). -/
theorem delay_zero (N Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (ρ : ℝ) (hN : ∀ i j, 0 ≤ N i j)
    (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ) (hρw : ∀ j, ρ * coupledW N j ≤ 1)
    (hb : ∀ i, 0 ≤ bbar i) :
    (∀ k i, delayCharge Abar bbar 0 k i = ((Abar ^ k) *ᵥ bbar) i) ∧
    ∀ i, delayG Abar bbar 0 i = (N *ᵥ bbar) i := by
  have hC : ∀ k i, delayCharge Abar bbar 0 k i = ((Abar ^ k) *ᵥ bbar) i := by
    intro k i
    unfold delayCharge
    simp only [Nat.sub_zero, Finset.Icc_self, Finset.sup'_singleton, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun m _ => by ring
  refine ⟨hC, fun i => ?_⟩
  unfold delayG
  simp only [hC]
  exact (pow_mulVec_hasSum N Abar bbar ρ i hN hA hinv hρ0 hρw hb).tsum_eq

end Delay

/-! ### A response that rises and then falls -/

section Unimodal

/-- The largest value of `h` over the window of lags `max(0, k − D) … k`. -/
noncomputable def slidingMax (h : ℕ → ℝ) (D k : ℕ) : ℝ :=
  (Finset.Icc (k - D) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k D)) h

/-- (helper) The sliding maximum of a response that rises to its peak at `p` and falls after it: `h k` up to the
peak, the peak for `D` more rounds, and `h (k − D)` after. -/
theorem slidingMax_unimodal_eq (h : ℕ → ℝ) (p D : ℕ) (hup : ∀ j < p, h j ≤ h (j + 1))
    (hdown : ∀ j ≥ p, h (j + 1) ≤ h j) (k : ℕ) :
    slidingMax h D k = if k ≤ p then h k else if k ≤ p + D then h p else h (k - D) := by
  have mup : ∀ a b, a ≤ b → b ≤ p → h a ≤ h b := by
    intro a b hab hbp
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with h1 | h1
      · rw [h1]
      · exact le_trans (ih (by omega) (by omega)) (hup b (by omega))
  have mdown : ∀ a b, p ≤ a → a ≤ b → h b ≤ h a := by
    intro a b hpa hab
    induction b with
    | zero => rw [Nat.le_zero.mp hab]
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with h1 | h1
      · rw [h1]
      · exact le_trans (hdown b (by omega)) (ih (by omega))
  have peak : ∀ j, h j ≤ h p := by
    intro j
    rcases le_total j p with hj | hj
    · exact mup j p hj le_rfl
    · exact mdown p j le_rfl hj
  unfold slidingMax
  split_ifs with h1 h2
  · refine le_antisymm (Finset.sup'_le _ _ fun j hj => ?_) (Finset.le_sup' h (Finset.mem_Icc.mpr ⟨Nat.sub_le _ _, le_rfl⟩))
    exact mup j k (Finset.mem_Icc.mp hj).2 h1
  · refine le_antisymm (Finset.sup'_le _ _ fun j _ => peak j) (Finset.le_sup' h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  · refine le_antisymm (Finset.sup'_le _ _ fun j hj => ?_) (Finset.le_sup' h (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    exact mdown (k - D) j (by omega) (Finset.mem_Icc.mp hj).1

/-- **A response that rises and then falls (Proposition 11.4(f), the example's formula).** For a nonnegative
summable `h` that rises to its peak at `p` and falls after it, the sliding maxima over windows of `D + 1` lags are
summable and `Σ_k max_{max(0,k−D) ≤ j ≤ k} h j = Σ_j h j + D · h p`: the peak repeats for `D` more rounds. -/
theorem slidingMax_unimodal (h : ℕ → ℝ) (p D : ℕ) (hs : Summable h)
    (hup : ∀ j < p, h j ≤ h (j + 1)) (hdown : ∀ j ≥ p, h (j + 1) ≤ h j) :
    Summable (fun k => slidingMax h D k) ∧ ∑' k, slidingMax h D k = ∑' j, h j + D * h p := by
  have heq := slidingMax_unimodal_eq h p D hup hdown
  have hshift : ∀ j, slidingMax h D (j + (p + D)) = h (j + p) := by
    intro j
    rw [heq]
    split_ifs with h1 h2
    · have : D = 0 ∧ j = 0 := by omega
      rw [this.1, this.2]; simp
    · have : j = 0 := by omega
      rw [this]; simp
    · congr 1; omega
  have hsp : Summable (fun j => h (j + p)) := (summable_nat_add_iff p).mpr hs
  have hsM : Summable (fun k => slidingMax h D k) := by
    rw [← summable_nat_add_iff (p + D)]
    simpa [hshift] using hsp
  refine ⟨hsM, ?_⟩
  rw [← hsM.sum_add_tsum_nat_add (p + D), ← hs.sum_add_tsum_nat_add p]
  simp only [hshift]
  rw [Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range p, slidingMax h D x = ∑ x ∈ Finset.range p, h x :=
    Finset.sum_congr rfl fun x hx => by
      rw [heq]; simp only [show x ≤ p by have := Finset.mem_range.mp hx; omega, ↓reduceIte]
  have h2 : ∑ x ∈ Finset.range D, slidingMax h D (p + x) = D * h p := by
    rw [Finset.sum_congr rfl fun x hx => (show slidingMax h D (p + x) = h p by
      rw [heq]; have := Finset.mem_range.mp hx
      split_ifs with h3 h4
      · congr 1; omega
      · rfl
      · omega)]
    simp
  rw [h1, h2]; ring

end Unimodal

/-! ### Folding an admission once its latest round passes; one stock -/

section Fold

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Folding is sound (Proposition 11.4(f), the text after it).** `C(Δ + k; Δ) ≤ Abar ^ k C(Δ; Δ)` entrywise, since
`Abar ^ k ≥ 0` and a sum of maxima is at least the maximum of the sum: an admission may be charged `Abar ^ k C(Δ; Δ)`
in the `k`-th round after its latest one, and so folded into a vector upper stock. -/
theorem delay_fold_le (Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (Δ k : ℕ) (hA : ∀ i j, 0 ≤ Abar i j)
    (hb : ∀ i, 0 ≤ bbar i) (i : ι) :
    delayCharge Abar bbar Δ (Δ + k) i ≤ ((Abar ^ k) *ᵥ (fun l => delayCharge Abar bbar Δ Δ l)) i := by
  set M : ι → ι → ℝ := fun l m => (Finset.Icc (Δ - Δ) Δ).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le Δ Δ))
    (fun j => (Abar ^ j) l m) with hM
  have hrhs : ((Abar ^ k) *ᵥ (fun l => delayCharge Abar bbar Δ Δ l)) i
      = ∑ m, bbar m * ∑ l, (Abar ^ k) i l * M l m := by
    simp only [Matrix.mulVec, dotProduct, delayCharge, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by simp only [M]; ring
  rw [hrhs]
  unfold delayCharge
  refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (hb m)
  refine Finset.sup'_le _ _ fun j hj => ?_
  have hj' := Finset.mem_Icc.mp hj
  have hjk : j = k + (j - k) := by omega
  rw [hjk, pow_add, Matrix.mul_apply]
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (pow_nonneg_entry Abar hA k i l)
  exact Finset.le_sup' (fun j => (Abar ^ j) l m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- The folded charge: `C(k; Δ)` until the latest round, `Abar ^ (k − Δ) C(Δ; Δ)` after it. -/
noncomputable def foldCharge (Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (Δ k : ℕ) (i : ι) : ℝ :=
  if k ≤ Δ then delayCharge Abar bbar Δ k i
  else ((Abar ^ (k - Δ)) *ᵥ (fun l => delayCharge Abar bbar Δ Δ l)) i

/-- The folded gate's bound, as `delayBound` with the folded charges. -/
noncomputable def foldBound (Abar : Matrix ι ι ℝ) (bbar X0bar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (u : ℕ) (i : ι) :
    ℝ :=
  ((Abar ^ u) *ᵥ X0bar) i + ∑ s ∈ Finset.range u, e s * foldCharge Abar bbar (Δ s) (u - 1 - s) i

/-- **The folded gate is sound (Proposition 11.4(f), the text after it).** Every folded charge is at least the
charge, so `P u ≤` the folded bound, and a gate that admits only while the folded bound stays below `xstar` keeps
`P` below it too (and so, by `delay_tracks`, every stock on every path). -/
theorem delay_fold_sound (Abar : Matrix ι ι ℝ) (bbar X0bar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ)
    (hA : ∀ i j, 0 ≤ Abar i j) (hb : ∀ i, 0 ≤ bbar i) (he : ∀ s, 0 ≤ e s) (u : ℕ) (i : ι) :
    delayBound Abar bbar X0bar e Δ u i ≤ foldBound Abar bbar X0bar e Δ u i := by
  unfold delayBound foldBound
  refine add_le_add le_rfl (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (he s))
  unfold foldCharge
  split_ifs with h
  · exact le_rfl
  · have := delay_fold_le Abar bbar (Δ s) (u - 1 - s - Δ s) hA hb i
    rwa [show Δ s + (u - 1 - s - Δ s) = u - 1 - s by omega] at this

/-- **The folded gate's constant rate (Proposition 11.4(f), the text after it).** With `ρ > 0`, the folded charges
sum to `Σ_{k < D} C_i(k; D) + (N C(D; D))_i`. -/
theorem fold_hasSum (N Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (ρ : ℝ) (D : ℕ) (i : ι)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) :
    HasSum (fun k => foldCharge Abar bbar D k i)
      (∑ k ∈ Finset.range D, delayCharge Abar bbar D k i
        + (N *ᵥ (fun l => delayCharge Abar bbar D D l)) i) := by
  have h := pow_mulVec_hasSum N Abar (fun l => delayCharge Abar bbar D D l) ρ i hN hA hinv hρ0 hρw
    (fun l => delayCharge_nonneg Abar bbar hA hb D D l)
  have hshift : ∀ j, foldCharge Abar bbar D (j + D) i
      = ((Abar ^ j) *ᵥ (fun l => delayCharge Abar bbar D D l)) i := by
    intro j
    unfold foldCharge
    split_ifs with h1
    · have : j = 0 := by omega
      subst this; simp
    · rw [show j + D - D = j by omega]
  have h2 : HasSum (fun j => foldCharge Abar bbar D (j + D) i) ((N *ᵥ (fun l => delayCharge Abar bbar D D l)) i) := by
    simpa [hshift] using h
  have h4 : ∑ k ∈ Finset.range D, foldCharge Abar bbar D k i = ∑ k ∈ Finset.range D, delayCharge Abar bbar D k i :=
    Finset.sum_congr rfl fun k hk => by
      unfold foldCharge; simp only [show k ≤ D by have := Finset.mem_range.mp hk; omega, ↓reduceIte]
  rw [← hasSum_nat_add_iff' D, h4, add_sub_cancel_left]
  exact h2

/-- **The folded gate admits a constant forever exactly at its rate (Proposition 11.4(f), the text after it).** From
`X0bar = 0` with every delay `D` and `ρ > 0`, the folded gate admits a constant `e ≥ 0` in every round exactly when
`e · (Σ_{k < D} C_i(k; D) + (N C(D; D))_i) ≤ xstar i` for every stock. -/
theorem fold_constant_iff (N Abar : Matrix ι ι ℝ) (bbar xstar : ι → ℝ) (e ρ : ℝ) (D : ℕ)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) (he : 0 ≤ e) :
    (∀ t u i, foldBound Abar bbar 0 (fun s => if s ≤ t then e else 0) (fun _ => D) u i ≤ xstar i) ↔
      ∀ i, e * (∑ k ∈ Finset.range D, delayCharge Abar bbar D k i
        + (N *ᵥ (fun l => delayCharge Abar bbar D D l)) i) ≤ xstar i := by
  have hc0 : ∀ k i, 0 ≤ foldCharge Abar bbar D k i := by
    intro k i
    unfold foldCharge
    split_ifs
    · exact delayCharge_nonneg Abar bbar hA hb D k i
    · simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_nonneg fun m _ =>
        mul_nonneg (pow_nonneg_entry Abar hA _ i m) (delayCharge_nonneg Abar bbar hA hb D D m)
  have hrec : ∀ t u i, foldBound Abar bbar 0 (fun s => if s ≤ t then e else 0) (fun _ => D) u i
      = ∑ s ∈ Finset.range u, (if s ≤ t then e else 0) * foldCharge Abar bbar D (u - 1 - s) i := by
    intro t u i; simp [foldBound]
  have hpart : ∀ u i, foldBound Abar bbar 0 (fun s => if s ≤ u - 1 then e else 0) (fun _ => D) u i
      = e * ∑ k ∈ Finset.range u, foldCharge Abar bbar D k i := by
    intro u i
    rw [hrec, Finset.mul_sum, ← Finset.sum_range_reflect (fun k => e * foldCharge Abar bbar D k i) u]
    refine Finset.sum_congr rfl fun s hs => ?_
    have : s ≤ u - 1 := by have := Finset.mem_range.mp hs; omega
    simp [this]
  constructor
  · intro h i
    by_contra hc
    push Not at hc
    have hs := (fold_hasSum N Abar bbar ρ D i hN hA hinv hρ0 hρw hb).tendsto_sum_nat
    obtain ⟨K, hK⟩ := ((hs.const_mul e).eventually (lt_mem_nhds hc)).exists
    have := h (K - 1) K i
    rw [hpart] at this
    linarith
  · intro hG t u i
    rw [hrec]
    calc ∑ s ∈ Finset.range u, (if s ≤ t then e else 0) * foldCharge Abar bbar D (u - 1 - s) i
        ≤ ∑ s ∈ Finset.range u, e * foldCharge Abar bbar D (u - 1 - s) i :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (by split_ifs <;> simp [he]) (hc0 _ i)
      _ = e * ∑ k ∈ Finset.range u, foldCharge Abar bbar D k i := by
          rw [← Finset.mul_sum, Finset.sum_range_reflect (fun k => foldCharge Abar bbar D k i) u]
      _ ≤ e * (∑ k ∈ Finset.range D, delayCharge Abar bbar D k i
            + (N *ᵥ (fun l => delayCharge Abar bbar D D l)) i) :=
          mul_le_mul_of_nonneg_left ((fold_hasSum N Abar bbar ρ D i hN hA hinv hρ0 hρw hb).summable.sum_le_tsum _
            (fun k _ => hc0 k i) |>.trans_eq (fold_hasSum N Abar bbar ρ D i hN hA hinv hρ0 hρw hb).tsum_eq) he
      _ ≤ xstar i := hG i

end Fold

section Scalar

/-- (helper) Powers of a one-by-one matrix. -/
theorem unit_pow (a : ℝ) (k : ℕ) (i j : Unit) : ((Matrix.of fun _ _ : Unit => a) ^ k) i j = a ^ k := by
  induction k generalizing i j with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fintype.sum_unique, ih, Matrix.of_apply, pow_succ]

/-- **One stock: the charge is the whole dose until the latest round and its decay after (Proposition 11.4(f), the
text after it).** With `Abar = 1 − r_lo` and `bbar = g_hi`, `C(k; Δ) = g_hi (1 − r_lo) ^ (k − Δ)` (the exponent cut
at `0`). -/
theorem scalar_charge (r_lo g_hi : ℝ) (hr0 : 0 ≤ r_lo) (hr1 : r_lo ≤ 1) (Δ k : ℕ) (i : Unit) :
    delayCharge (Matrix.of fun _ _ : Unit => 1 - r_lo) (fun _ => g_hi) Δ k i = g_hi * (1 - r_lo) ^ (k - Δ) := by
  unfold delayCharge
  rw [Fintype.sum_unique]
  congr 1
  simp only [unit_pow]
  refine le_antisymm (Finset.sup'_le _ _ fun j hj => ?_)
    (Finset.le_sup' (fun j => (1 - r_lo) ^ j) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.sub_le k Δ⟩))
  exact pow_le_pow_of_le_one (by linarith) (by linarith) (Finset.mem_Icc.mp hj).1

/-- (helper) The register's decayed part in closed form. -/
theorem regU_closed (r_lo g_hi U0 : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) :
    regU r_lo g_hi U0 e Δ t = (1 - r_lo) ^ t * U0
      + g_hi * ∑ s ∈ Finset.range t, if s + Δ s < t then e s * (1 - r_lo) ^ (t - 1 - (s + Δ s)) else 0 := by
  induction t with
  | zero => simp [regU]
  | succ t ih =>
    rw [regU, ih]
    have hsplit : ∀ s ∈ Finset.range (t + 1),
        (if s + Δ s < t + 1 then e s * (1 - r_lo) ^ (t + 1 - 1 - (s + Δ s)) else 0)
          = (1 - r_lo) * (if s + Δ s < t then e s * (1 - r_lo) ^ (t - 1 - (s + Δ s)) else 0)
            + (if s + Δ s = t then e s else 0) := by
      intro s _
      by_cases h1 : s + Δ s < t
      · have h2 : s + Δ s ≠ t := by omega
        rw [ite_eq_left (show s + Δ s < t + 1 by omega), ite_eq_left h1, ite_eq_right h2,
          show t + 1 - 1 - (s + Δ s) = (t - 1 - (s + Δ s)) + 1 by omega, pow_succ]
        ring
      · by_cases h2 : s + Δ s = t
        · rw [ite_eq_left (show s + Δ s < t + 1 by omega), ite_eq_right h1, ite_eq_left h2,
            show t + 1 - 1 - (s + Δ s) = 0 by omega]
          ring
        · rw [ite_eq_right (show ¬ s + Δ s < t + 1 by omega), ite_eq_right h1, ite_eq_right h2]
          ring
    have hlast : ∑ s ∈ Finset.range (t + 1), (if s + Δ s < t then e s * (1 - r_lo) ^ (t - 1 - (s + Δ s)) else 0)
        = ∑ s ∈ Finset.range t, (if s + Δ s < t then e s * (1 - r_lo) ^ (t - 1 - (s + Δ s)) else 0) := by
      rw [Finset.sum_range_succ, ite_eq_right (show ¬ t + Δ t < t by omega), add_zero]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hlast]
    ring

/-- **With one stock the gate of (f) is the register of Proposition 11.1(d) (Proposition 11.4(f), the text after
it).** For `ι = Unit`, `Abar = 1 − r_lo`, `bbar = g_hi` and `X0bar = U0`, the bound is the register:
`P t = U t + R t` (`Veil.Stock2.regU`, `regR`). Since `U + R` does not rise without admissions
(`Veil.Stock2.register_noninc`), checking `u = t` suffices, which is the gate of 11.1(d). -/
theorem scalar_is_register (r_lo g_hi U0 : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) (hr0 : 0 ≤ r_lo) (hr1 : r_lo ≤ 1) :
    delayBound (Matrix.of fun _ _ : Unit => 1 - r_lo) (fun _ => g_hi) (fun _ => U0) e Δ t ()
      = regU r_lo g_hi U0 e Δ t + regR g_hi e Δ t := by
  unfold delayBound
  rw [regU_closed, regR]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_unique, unit_pow, scalar_charge r_lo g_hi hr0 hr1]
  rw [add_assoc]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hst := Finset.mem_range.mp hs
  by_cases h : s + Δ s < t
  · simp only [h, ↓reduceIte, show ¬ t ≤ s + Δ s by omega, mul_zero, add_zero]
    rw [show t - 1 - s - Δ s = t - 1 - (s + Δ s) by omega]; ring
  · simp only [h, ↓reduceIte, show t ≤ s + Δ s by omega, mul_zero, zero_add]
    rw [show t - 1 - s - Δ s = 0 by omega]; ring

/-- **One stock: the most any sound gate sustains (Proposition 11.4(f), the text after it).** With `0 < r_lo ≤ 1`,
`g_hi > 0` and every delay `D`, `G(D) = g_hi (D + 1 / r_lo)`, so a constant `e ≥ 0` is admitted forever from empty
(and is the most a sound gate sustains, by `delay_constant_iff` and `delay_no_sound_gate`) exactly when
`e ≤ r_lo · xstar / (g_hi (1 + r_lo D))`. -/
theorem scalar_rate (r_lo g_hi xstar : ℝ) (D : ℕ) (hr0 : 0 < r_lo) (hr1 : r_lo ≤ 1) (hg : 0 < g_hi) :
    delayG (Matrix.of fun _ _ : Unit => 1 - r_lo) (fun _ => g_hi) D () = g_hi * (D + 1 / r_lo) ∧
    ∀ e : ℝ, e * (g_hi * (D + 1 / r_lo)) ≤ xstar ↔ e ≤ r_lo * xstar / (g_hi * (1 + r_lo * D)) := by
  have hgeo : Summable (fun j : ℕ => g_hi * (1 - r_lo) ^ j) :=
    (summable_geometric_of_lt_one (by linarith) (by linarith)).mul_left g_hi
  have hs : Summable (fun k => delayCharge (Matrix.of fun _ _ : Unit => 1 - r_lo) (fun _ => g_hi) D k ()) := by
    rw [← summable_nat_add_iff D]
    simpa [scalar_charge r_lo g_hi hr0.le hr1] using hgeo
  refine ⟨?_, fun e => ?_⟩
  · unfold delayG
    rw [← hs.sum_add_tsum_nat_add D]
    simp only [scalar_charge r_lo g_hi hr0.le hr1, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl fun k hk => by
      rw [show k - D = 0 by have := Finset.mem_range.mp hk; omega]]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by linarith) (by linarith)]
    simp
    field_simp
  · have hpos : 0 < g_hi * (1 + r_lo * D) := by positivity
    rw [le_div_iff₀ hpos]
    have : g_hi * ((D : ℝ) + 1 / r_lo) = g_hi * (1 + r_lo * D) / r_lo := by field_simp; ring
    rw [this, mul_div_assoc', div_le_iff₀ hr0]
    constructor <;> intro h <;> linarith

end Scalar

/-! ### The worked example: two stocks, effects up to three rounds late -/

section Worked

/-- What one unit landed `j` rounds earlier adds to the first stock: `((97/100)^j + (93/100)^j)/20`. -/
noncomputable def exH1 (j : ℕ) : ℝ := ((97 / 100 : ℝ) ^ j + (93 / 100) ^ j) / 20

/-- What one unit landed `j` rounds earlier adds to the second stock: `((97/100)^j − (93/100)^j)/20`. -/
noncomputable def exH2 (j : ℕ) : ℝ := ((97 / 100 : ℝ) ^ j - (93 / 100) ^ j) / 20

/-- (helper) The first column of `Abar ^ j` in the example. -/
theorem ex_pow (j : ℕ) :
    (coupledAbarEx ^ j) 0 0 = ((97 / 100 : ℝ) ^ j + (93 / 100) ^ j) / 2 ∧
    (coupledAbarEx ^ j) 1 0 = ((97 / 100 : ℝ) ^ j - (93 / 100) ^ j) / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, ih.1, ih.2]
    simp only [coupledAbarEx, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, pow_succ]
    constructor <;> ring

/-- (helper) A nonnegative factor passes through a maximum. -/
theorem sup'_const_mul (s : Finset ℕ) (H : s.Nonempty) (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    c * s.sup' H f = s.sup' H (fun j => c * f j) :=
  Finset.apply_sup'_eq_sup'_comp H (fun x => c * x) (fun x y => mul_max_of_nonneg x y hc)

/-- (helper) In the example the charge is the sliding maximum of the response: `C_i(k; D) = max h_i` over the
window. -/
theorem ex_charge (D k : ℕ) :
    delayCharge coupledAbarEx coupledBEx D k 0 = slidingMax exH1 D k ∧
    delayCharge coupledAbarEx coupledBEx D k 1 = slidingMax exH2 D k := by
  unfold delayCharge slidingMax
  simp only [Fin.sum_univ_two, coupledBEx, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
    add_zero]
  constructor
  · rw [sup'_const_mul _ _ _ _ (by norm_num)]
    congr 1; funext j; rw [(ex_pow j).1, exH1]; ring
  · rw [sup'_const_mul _ _ _ _ (by norm_num)]
    congr 1; funext j; rw [(ex_pow j).2, exH2]; ring

/-- (helper) `(93/100)^j = (97/100)^j (93/97)^j`. -/
theorem ex_ratio (j : ℕ) : (93 / 100 : ℝ) ^ j = (97 / 100) ^ j * (93 / 97) ^ j := by
  rw [← mul_pow]; norm_num

/-- **The example's responses (Proposition 11.4(f), the text after it).** `Abar ^ j bbar = (h_1(j), h_2(j))`; the
first falls from `1/10`; the second is `0` at `j = 0`, rises to its peak at `j = 21` and falls after it (strictly on
both sides of the peak). -/
theorem worked_delay_responses :
    (∀ j, ((coupledAbarEx ^ j) *ᵥ coupledBEx) 0 = exH1 j ∧ ((coupledAbarEx ^ j) *ᵥ coupledBEx) 1 = exH2 j) ∧
    exH1 0 = 1 / 10 ∧ (∀ j, exH1 (j + 1) ≤ exH1 j) ∧ exH2 0 = 0 ∧
    (∀ j < 21, exH2 j ≤ exH2 (j + 1)) ∧ (∀ j ≥ 21, exH2 (j + 1) ≤ exH2 j) ∧
    exH2 20 < exH2 21 ∧ exH2 22 < exH2 21 := by
  refine ⟨fun j => ?_, by norm_num [exH1], fun j => ?_, by norm_num [exH2], fun j hj => ?_, fun j hj => ?_,
    by norm_num [exH2], by norm_num [exH2]⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, coupledBEx, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero, (ex_pow j).1, (ex_pow j).2, exH1, exH2]
    constructor <;> ring
  · unfold exH1
    have h1 : (97 / 100 : ℝ) ^ (j + 1) ≤ (97 / 100) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (93 / 100 : ℝ) ^ (j + 1) ≤ (93 / 100) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  · unfold exH2
    have hr : (93 / 97 : ℝ) ^ 20 ≤ (93 / 97) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h20 : (3 : ℝ) ≤ 7 * (93 / 97) ^ 20 := by norm_num
    have ha : (0 : ℝ) ≤ (97 / 100) ^ j := by positivity
    rw [pow_succ, pow_succ, ex_ratio j]
    nlinarith [mul_le_mul_of_nonneg_left hr ha]
  · unfold exH2
    have hr : (93 / 97 : ℝ) ^ j ≤ (93 / 97) ^ 21 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have h21 : 7 * (93 / 97 : ℝ) ^ 21 ≤ 3 := by norm_num
    have ha : (0 : ℝ) ≤ (97 / 100) ^ j := by positivity
    rw [pow_succ, pow_succ, ex_ratio j]
    nlinarith [mul_le_mul_of_nonneg_left hr ha]

/-- (helper) The responses' sums: `Σ_j h_1(j) = 50/21`, `Σ_j h_2(j) = 20/21`. -/
theorem ex_hasSum : HasSum exH1 (50 / 21) ∧ HasSum exH2 (20 / 21) := by
  have g1 := hasSum_geometric_of_lt_one (r := (97 / 100 : ℝ)) (by norm_num) (by norm_num)
  have g2 := hasSum_geometric_of_lt_one (r := (93 / 100 : ℝ)) (by norm_num) (by norm_num)
  constructor
  · have := (g1.add g2).div_const 20
    convert this using 1
    · funext i; rfl
    · norm_num
  · have := (g1.sub g2).div_const 20
    convert this using 1
    · funext i; rfl
    · norm_num

/-- (helper) `G_1(D) = 50/21 + D/10` and `G_2(D) = 20/21 + D h_2(21)` for every delay `D`. -/
theorem ex_G (D : ℕ) :
    delayG coupledAbarEx coupledBEx D 0 = 50 / 21 + D * (1 / 10) ∧
    delayG coupledAbarEx coupledBEx D 1 = 20 / 21 + D * exH2 21 := by
  have hr := worked_delay_responses
  obtain ⟨_, h10, hd1, _, hu2, hd2, _, _⟩ := hr
  constructor
  · unfold delayG
    simp only [(ex_charge D _).1]
    rw [(slidingMax_unimodal exH1 0 D ex_hasSum.1.summable (fun j hj => absurd hj (Nat.not_lt_zero j))
      (fun j _ => hd1 j)).2, ex_hasSum.1.tsum_eq, h10]
  · unfold delayG
    simp only [(ex_charge D _).2]
    rw [(slidingMax_unimodal exH2 21 D ex_hasSum.2.summable hu2 hd2).2, ex_hasSum.2.tsum_eq]

/-- **The example's rates with effects up to three rounds late (Proposition 11.4(f), the text after it).**
`G_1(3) = 50/21 + 3/10 = 563/210`; `G_2(3) = 20/21 + 3 h_2(21)`, between `0.99875` and `0.99885` (printed
`0.9988`); a constant `e ≥ 0` is admitted forever from empty (`delay_constant_iff`), and some path passes a threshold
otherwise (`delay_no_sound_gate`), exactly when `e ≤ 210/563`; `210/563` is `0.373` to three places; the weighted
register (Proposition 11.1(d) on `w'X` with recovery `3/100`, potency `10/3`, threshold `50/3`, delay `3`) sustains
`(3/100)(50/3)/((10/3)(1 + 3 · 3/100)) = 15/109`, `0.138` to three places (`scalar_rate`); and the ratio is `2.71`
to two places. -/
theorem worked_delay_rates :
    delayG coupledAbarEx coupledBEx 3 0 = 563 / 210 ∧
    delayG coupledAbarEx coupledBEx 3 1 = 20 / 21 + 3 * (((97 / 100 : ℝ) ^ 21 - (93 / 100) ^ 21) / 20) ∧
    (99875 / 100000 : ℝ) ≤ delayG coupledAbarEx coupledBEx 3 1 ∧
    delayG coupledAbarEx coupledBEx 3 1 < 99885 / 100000 ∧
    (∀ e : ℝ, 0 ≤ e → ((∀ i, e * delayG coupledAbarEx coupledBEx 3 i ≤ coupledXEx i) ↔ e ≤ 210 / 563)) ∧
    (3725 / 10000 : ℝ) ≤ 210 / 563 ∧ (210 / 563 : ℝ) < 3735 / 10000 ∧
    (∀ e : ℝ, e * (10 / 3 * ((3 : ℕ) + 1 / (3 / 100))) ≤ 50 / 3 ↔
      e ≤ 3 / 100 * (50 / 3) / (10 / 3 * (1 + 3 / 100 * (3 : ℕ)))) ∧
    (3 / 100 : ℝ) * (50 / 3) / (10 / 3 * (1 + 3 / 100 * 3)) = 15 / 109 ∧
    (1375 / 10000 : ℝ) ≤ 15 / 109 ∧ (15 / 109 : ℝ) < 1385 / 10000 ∧
    (2705 / 1000 : ℝ) ≤ (210 / 563) / (15 / 109) ∧ (210 / 563 : ℝ) / (15 / 109) < 2715 / 1000 := by
  obtain ⟨hG1, hG2⟩ := ex_G 3
  rw [show (50 / 21 : ℝ) + ((3 : ℕ) : ℝ) * (1 / 10) = 563 / 210 by norm_num] at hG1
  have hG2' : delayG coupledAbarEx coupledBEx 3 1 = 20 / 21 + 3 * (((97 / 100 : ℝ) ^ 21 - (93 / 100) ^ 21) / 20) := by
    rw [hG2, exH2]; norm_num
  refine ⟨hG1, hG2', by rw [hG2']; norm_num, by rw [hG2']; norm_num, fun e he => ?_,
    by norm_num, by norm_num,
    (scalar_rate (3 / 100) (10 / 3) (50 / 3) 3 (by norm_num) (by norm_num) (by norm_num)).2, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  simp only [Fin.forall_fin_two, hG1, hG2', coupledXEx, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h
    have := h.1
    linarith
  · intro h
    constructor
    · calc e * (563 / 210) ≤ 210 / 563 * (563 / 210) := by gcongr
        _ = 1 := by norm_num
    · have hb : 20 / 21 + 3 * (((97 / 100 : ℝ) ^ 21 - (93 / 100) ^ 21) / 20) ≤ 1 := by norm_num
      have hb0 : 0 ≤ 20 / 21 + 3 * (((97 / 100 : ℝ) ^ 21 - (93 / 100) ^ 21) / 20) := by norm_num
      calc e * (20 / 21 + 3 * (((97 / 100 : ℝ) ^ 21 - (93 / 100) ^ 21) / 20)) ≤ 210 / 563 * 1 :=
            mul_le_mul h hb hb0 (by norm_num)
        _ ≤ 1 / 2 := by norm_num

/-- **Immediate effects in the example (Proposition 11.4(f) with `D = 0`, the text after it).** `G(0) = N bbar =
(50/21, 20/21)`, a constant `e ≥ 0` is admitted forever exactly when `e ≤ 21/50 = 0.42`, the weighted gate's
`0.15 = 3/20` (`Veil.Stock2.worked_coupled_example`), and the ratio is `2.8`. -/
theorem worked_delay_immediate :
    delayG coupledAbarEx coupledBEx 0 0 = 50 / 21 ∧ delayG coupledAbarEx coupledBEx 0 1 = 20 / 21 ∧
    (∀ e : ℝ, 0 ≤ e → ((∀ i, e * delayG coupledAbarEx coupledBEx 0 i ≤ coupledXEx i) ↔ e ≤ 21 / 50)) ∧
    (21 / 50 : ℝ) / (3 / 20) = 14 / 5 := by
  obtain ⟨hG1, hG2⟩ := ex_G 0
  simp only [Nat.cast_zero, zero_mul, add_zero] at hG1 hG2
  refine ⟨hG1, hG2, fun e he => ?_, by norm_num⟩
  simp only [Fin.forall_fin_two, hG1, hG2, coupledXEx, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h; linarith [h.1]
  · intro h; constructor <;> linarith

/-- **Folding in the example (Proposition 11.4(f), the text after it).** With every delay `3`, the folded charges
sum to `G'_1 = 3/10 + 50/21 + (200/21) h_2(3)` and `G'_2 = h_2(1) + h_2(2) + 20/21 + (500/21) h_2(3)`; the folded
gate admits a constant `e ≥ 0` forever exactly when `e ≤ 1/G'_1` (`fold_constant_iff`), which lies between `0.36596`
and `0.36597` (printed `0.366`), below the `210/563` of the gate of (f). -/
theorem worked_delay_fold :
    (∑ k ∈ Finset.range 3, delayCharge coupledAbarEx coupledBEx 3 k 0
        + (coupledNEx *ᵥ (fun l => delayCharge coupledAbarEx coupledBEx 3 3 l)) 0
      = 3 / 10 + 50 / 21 + 200 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20)) ∧
    (∑ k ∈ Finset.range 3, delayCharge coupledAbarEx coupledBEx 3 k 1
        + (coupledNEx *ᵥ (fun l => delayCharge coupledAbarEx coupledBEx 3 3 l)) 1
      = ((97 / 100 : ℝ) - 93 / 100) / 20 + ((97 / 100 : ℝ) ^ 2 - (93 / 100) ^ 2) / 20 + 20 / 21
        + 500 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20)) ∧
    (∀ e : ℝ, 0 ≤ e →
      ((∀ i, e * (∑ k ∈ Finset.range 3, delayCharge coupledAbarEx coupledBEx 3 k i
        + (coupledNEx *ᵥ (fun l => delayCharge coupledAbarEx coupledBEx 3 3 l)) i) ≤ coupledXEx i) ↔
       e ≤ 1 / (3 / 10 + 50 / 21 + 200 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20)))) ∧
    (36596 / 100000 : ℝ) ≤ 1 / (3 / 10 + 50 / 21 + 200 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20)) ∧
    1 / (3 / 10 + 50 / 21 + 200 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20)) < 36597 / 100000 ∧
    1 / (3 / 10 + 50 / 21 + 200 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20)) < 210 / 563 := by
  obtain ⟨_, _, hd1, _, hu2, hd2, _, _⟩ := worked_delay_responses
  have c1 : ∀ k ≤ 3, delayCharge coupledAbarEx coupledBEx 3 k 0 = 1 / 10 := by
    intro k hk
    rw [(ex_charge 3 k).1, slidingMax_unimodal_eq exH1 0 3 (fun j hj => absurd hj (Nat.not_lt_zero j))
      (fun j _ => hd1 j)]
    split_ifs with h1
    · rw [Nat.le_zero.mp h1]; norm_num [exH1]
    · norm_num [exH1]
  have c2 : ∀ k ≤ 3, delayCharge coupledAbarEx coupledBEx 3 k 1 = exH2 k := by
    intro k hk
    rw [(ex_charge 3 k).2, slidingMax_unimodal_eq exH2 21 3 hu2 hd2]
    simp only [show k ≤ 21 by omega, ↓reduceIte]
  have hN : ∀ i, (coupledNEx *ᵥ (fun l => delayCharge coupledAbarEx coupledBEx 3 3 l)) i
      = coupledNEx i 0 * (1 / 10) + coupledNEx i 1 * exH2 3 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c1 3 le_rfl, c2 3 le_rfl]
  have e1 : ∑ k ∈ Finset.range 3, delayCharge coupledAbarEx coupledBEx 3 k 0
      + (coupledNEx *ᵥ (fun l => delayCharge coupledAbarEx coupledBEx 3 3 l)) 0
      = 3 / 10 + 50 / 21 + 200 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20) := by
    rw [hN]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c1 0 (by norm_num), c1 1 (by norm_num),
      c1 2 (by norm_num), coupledNEx, exH2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    norm_num
  have e2 : ∑ k ∈ Finset.range 3, delayCharge coupledAbarEx coupledBEx 3 k 1
      + (coupledNEx *ᵥ (fun l => delayCharge coupledAbarEx coupledBEx 3 3 l)) 1
      = ((97 / 100 : ℝ) - 93 / 100) / 20 + ((97 / 100 : ℝ) ^ 2 - (93 / 100) ^ 2) / 20 + 20 / 21
        + 500 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20) := by
    rw [hN]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, c2 0 (by norm_num), c2 1 (by norm_num),
      c2 2 (by norm_num), coupledNEx, exH2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    norm_num
  refine ⟨e1, e2, fun e he => ?_, by norm_num, by norm_num, by norm_num⟩
  simp only [Fin.forall_fin_two, e1, e2, coupledXEx, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hpos : (0 : ℝ) < 3 / 10 + 50 / 21 + 200 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20) := by norm_num
  rw [le_div_iff₀ hpos]
  constructor
  · intro h; linarith [h.1]
  · intro h
    refine ⟨by linarith, ?_⟩
    have hb : ((97 / 100 : ℝ) - 93 / 100) / 20 + ((97 / 100 : ℝ) ^ 2 - (93 / 100) ^ 2) / 20 + 20 / 21
        + 500 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20)
        ≤ (1 / 2) * (3 / 10 + 50 / 21 + 200 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20)) := by norm_num
    have hb0 : (0 : ℝ) ≤ ((97 / 100 : ℝ) - 93 / 100) / 20 + ((97 / 100 : ℝ) ^ 2 - (93 / 100) ^ 2) / 20 + 20 / 21
        + 500 / 21 * (((97 / 100 : ℝ) ^ 3 - (93 / 100) ^ 3) / 20) := by norm_num
    nlinarith

/-- **The schedules enumerated (the text after Proposition 11.4).** Each of `T` admissions with delay `3` has four
landing rounds, so the whole-admission schedules over horizons `1` to `6` number `4 + 16 + … + 4096 = 5,460`. The
enumeration itself is a finite check of `delay_tracks` and `delay_attained`, which hold for every schedule and every
split. -/
theorem worked_schedule_count : ∑ T ∈ Finset.Icc 1 6, 4 ^ T = 5460 ∧ 4 ^ 6 = 4096 := by decide

end Worked

/-! ## Proposition 11.8(3): sites and ages together -/

section Aged

variable {ι : Type*} [Fintype ι]

/-- The pooled cost of next-round rates `q` against an aged record: weights `w s τ ≥ 0` on sites `s` and past rounds
`τ ∈ S`, ages `t + 1 − τ`, rises `d s`: `Σ_{s,τ} w s τ · max(0, q s − d s (t + 1 − τ))`. -/
noncomputable def agedCost (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (d q : ι → ℝ) : ℝ :=
  ∑ s, ∑ τ ∈ S, w s τ * max 0 (q s - d s * ((t + 1 - τ : ℤ) : ℝ))

/-- The program's feasible set: next-round rates `q ∈ [0, 1]` with pooled cost at most `U`. -/
def agedFeasible (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (d : ι → ℝ) (U : ℝ) : Set (ι → ℝ) :=
  {q | (∀ s, 0 ≤ q s ∧ q s ≤ 1) ∧ agedCost w S t d q ≤ U}

/-- **`Q*` of Proposition 11.8(3)**: the largest `Σ_s w' s · q s` over the feasible set. -/
noncomputable def agedQ (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (d : ι → ℝ) (U : ℝ) (w' : ι → ℝ) : ℝ :=
  sSup ((fun q => ∑ s, w' s * q s) '' agedFeasible w S t d U)

/-- (helper) The program's values are bounded above. -/
theorem aged_bdd (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (d : ι → ℝ) (U : ℝ) (w' : ι → ℝ) :
    BddAbove ((fun q => ∑ s, w' s * q s) '' agedFeasible w S t d U) := by
  refine ⟨∑ s, |w' s|, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  refine Finset.sum_le_sum fun s _ => ?_
  calc w' s * q s ≤ |w' s * q s| := le_abs_self _
    _ = |w' s| * q s := by rw [abs_mul, abs_of_nonneg (hq.1 s).1]
    _ ≤ |w' s| * 1 := mul_le_mul_of_nonneg_left (hq.1 s).2 (abs_nonneg _)
    _ = |w' s| := mul_one _

/-- (helper) A path's rates at the next round are feasible. -/
theorem aged_next_feasible (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (d : ι → ℝ) (U : ℝ) (p : ι → ℤ → ℝ)
    (hw : ∀ s τ, 0 ≤ w s τ) (hS : ∀ τ ∈ S, τ ≤ t) (hp : ∀ s τ, 0 ≤ p s τ ∧ p s τ ≤ 1)
    (hrise : ∀ s τ, p s (τ + 1) ≤ p s τ + d s) (hpool : ∑ s, ∑ τ ∈ S, w s τ * p s τ ≤ U) :
    (fun s => p s (t + 1)) ∈ agedFeasible w S t d U := by
  refine ⟨fun s => hp s (t + 1), le_trans (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun τ hτ => ?_) hpool⟩
  apply mul_le_mul_of_nonneg_left _ (hw s τ)
  have hn : (0 : ℤ) ≤ t + 1 - τ := by linarith [hS τ hτ]
  have h := window_rise_le (p s) (d s) (hrise s) (t + 1 - τ).toNat τ
  have e1 : (((t + 1 - τ).toNat : ℕ) : ℤ) = t + 1 - τ := Int.toNat_of_nonneg hn
  have e2 : (((t + 1 - τ).toNat : ℕ) : ℝ) = ((t + 1 - τ : ℤ) : ℝ) := by rw [← Int.cast_natCast, e1]
  rw [e1, e2, show τ + (t + 1 - τ) = t + 1 by ring] at h
  exact max_le (hp s τ).1 (by linarith)

/-- **The bound (Proposition 11.8(3)).** Let rates `p s τ ∈ [0, 1]` rise by at most `d s` a round at each site, and
let the aged pooled record have `Σ_{s, τ ∈ S} w s τ · p s τ ≤ U` over past rounds `τ ≤ t` with weights `w s τ ≥ 0`.
Then the next round's rates are feasible for the program, so under any shares `w'`,
`Σ_s w' s · p s (t + 1) ≤ Q*`. -/
theorem aged_bound (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (d : ι → ℝ) (U : ℝ) (w' : ι → ℝ) (p : ι → ℤ → ℝ)
    (hw : ∀ s τ, 0 ≤ w s τ) (hS : ∀ τ ∈ S, τ ≤ t) (hp : ∀ s τ, 0 ≤ p s τ ∧ p s τ ≤ 1)
    (hrise : ∀ s τ, p s (τ + 1) ≤ p s τ + d s) (hpool : ∑ s, ∑ τ ∈ S, w s τ * p s τ ≤ U) :
    ∑ s, w' s * p s (t + 1) ≤ agedQ w S t d U w' := by
  exact le_csSup (aged_bdd w S t d U w') ⟨_, aged_next_feasible w S t d U p hw hS hp hrise hpool, rfl⟩

/-- The truncated ramp at a site: `max(0, q − d (t + 1 − τ))` up to round `t + 1`, and `q` after. -/
noncomputable def agedRamp (q d : ℝ) (t τ : ℤ) : ℝ :=
  if τ ≤ t + 1 then max 0 (q - d * ((t + 1 - τ : ℤ) : ℝ)) else q

/-- (helper) The program has a maximizer. -/
theorem aged_max_exists (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (d : ι → ℝ) (U : ℝ) (w' : ι → ℝ)
    (hd : ∀ s, 0 ≤ d s) (hS : ∀ τ ∈ S, τ ≤ t) (hU : 0 ≤ U) :
    ∃ q ∈ agedFeasible w S t d U, ∑ s, w' s * q s = agedQ w S t d U w' ∧
      ∀ q' ∈ agedFeasible w S t d U, ∑ s, w' s * q' s ≤ ∑ s, w' s * q s := by
  have hcont : Continuous (fun q : ι → ℝ => agedCost w S t d q) := by
    unfold agedCost; fun_prop
  have hK : IsCompact (agedFeasible w S t d U) := by
    have : agedFeasible w S t d U = Set.Icc (0 : ι → ℝ) 1 ∩ {q | agedCost w S t d q ≤ U} := by
      ext q; simp [agedFeasible, Set.mem_Icc, Pi.le_def, forall_and]
    rw [this]
    exact isCompact_Icc.inter_right (isClosed_le hcont continuous_const)
  have hne : (agedFeasible w S t d U).Nonempty := by
    refine ⟨0, fun s => ⟨le_refl 0, zero_le_one⟩, ?_⟩
    refine le_trans (le_of_eq ?_) hU
    unfold agedCost
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun τ hτ => ?_
    have ha : (0 : ℝ) ≤ ((t + 1 - τ : ℤ) : ℝ) := by
      have := hS τ hτ; exact_mod_cast (show (0 : ℤ) ≤ t + 1 - τ by linarith)
    rw [max_eq_left (by simp only [Pi.zero_apply]; nlinarith [hd s]), mul_zero]
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hne (by fun_prop : Continuous fun q : ι → ℝ => ∑ s, w' s * q s).continuousOn
  have hG : IsGreatest ((fun q => ∑ s, w' s * q s) '' agedFeasible w S t d U) (∑ s, w' s * q s) :=
    ⟨⟨q, hq, rfl⟩, by rintro _ ⟨q', hq', rfl⟩; exact hmax hq'⟩
  exact ⟨q, hq, hG.csSup_eq.symm, fun q' hq' => hmax hq'⟩

/-- (helper) A truncated ramp from `q ∈ [0, 1]` with `d ≥ 0` lies in `[0, 1]` and rises by at most `d` a round. -/
theorem agedRamp_props (q d : ℝ) (t : ℤ) (hq : 0 ≤ q ∧ q ≤ 1) (hd : 0 ≤ d) :
    (∀ τ, 0 ≤ agedRamp q d t τ ∧ agedRamp q d t τ ≤ 1) ∧ (∀ τ, agedRamp q d t (τ + 1) ≤ agedRamp q d t τ + d) := by
  refine ⟨fun τ => ?_, fun τ => ?_⟩
  · unfold agedRamp
    split_ifs with h
    · have ha : (0 : ℝ) ≤ ((t + 1 - τ : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ t + 1 - τ by linarith)
      exact ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [hq.2, hd])⟩
    · exact hq
  · unfold agedRamp
    split_ifs with h1 h2 h2
    · have e : ((t + 1 - τ : ℤ) : ℝ) = ((t + 1 - (τ + 1) : ℤ) : ℝ) + 1 := by push_cast; ring
      rw [e]
      rcases le_total 0 (q - d * (((t + 1 - (τ + 1) : ℤ) : ℝ) + 1)) with h | h
      · rw [max_eq_right h]
        exact max_le (by linarith) (by linarith)
      · rw [max_eq_left h]
        exact max_le (by linarith) (by linarith)
    · omega
    · have : τ = t + 1 := by omega
      subst this
      simp only [sub_self, Int.cast_zero, mul_zero, sub_zero, max_eq_right hq.1]
      linarith
    · linarith

/-- **The bound is attained (Proposition 11.8(3)).** With `d ≥ 0`, past rounds `τ ≤ t` and `U ≥ 0`, the
program has a maximizer `q`, and the truncated ramps `p s τ = max(0, q s − d s (t + 1 − τ))` for `τ ≤ t + 1` (and
`q s` after) lie in `[0, 1]`, rise by at most `d s` a round, have aged pooled record at most `U`, and are `q s` in
round `t + 1`: so `Σ_s w' s · p s (t + 1) = Q*`. -/
theorem aged_attained (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (d : ι → ℝ) (U : ℝ) (w' : ι → ℝ)
    (hd : ∀ s, 0 ≤ d s) (hS : ∀ τ ∈ S, τ ≤ t) (hU : 0 ≤ U) :
    ∃ q : ι → ℝ, (∀ s τ, 0 ≤ agedRamp (q s) (d s) t τ ∧ agedRamp (q s) (d s) t τ ≤ 1) ∧
      (∀ s τ, agedRamp (q s) (d s) t (τ + 1) ≤ agedRamp (q s) (d s) t τ + d s) ∧
      ∑ s, ∑ τ ∈ S, w s τ * agedRamp (q s) (d s) t τ ≤ U ∧
      (∀ s, agedRamp (q s) (d s) t (t + 1) = q s) ∧
      ∑ s, w' s * agedRamp (q s) (d s) t (t + 1) = agedQ w S t d U w' := by
  obtain ⟨q, hq, hval, -⟩ := aged_max_exists w S t d U w' hd hS hU
  have hat : ∀ s, agedRamp (q s) (d s) t (t + 1) = q s := by
    intro s; simp [agedRamp, max_eq_right (hq.1 s).1]
  refine ⟨q, fun s τ => (agedRamp_props (q s) (d s) t (hq.1 s) (hd s)).1 τ,
    fun s τ => (agedRamp_props (q s) (d s) t (hq.1 s) (hd s)).2 τ, ?_, hat, by simp only [hat]; exact hval⟩
  · refine le_trans (le_of_eq ?_) hq.2
    unfold agedCost
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun τ hτ => ?_
    have := hS τ hτ
    simp only [agedRamp, show τ ≤ t + 1 by omega, ↓reduceIte]

/-- (helper) The ages of past rounds are nonnegative. -/
theorem aged_age_nonneg (t τ : ℤ) (h : τ ≤ t) : (0 : ℝ) ≤ ((t + 1 - τ : ℤ) : ℝ) := by
  exact_mod_cast (show (0 : ℤ) ≤ t + 1 - τ by linarith)

/-- **All the work at one site is Proposition 11.7(1) (Proposition 11.8(3)).** With all the work of round `t + 1` at
site `s₀` (shares `w' = 1` at `s₀`, `0` elsewhere), `W = Σ_τ w s₀ τ > 0`, `d ≥ 0` and past rounds `τ ≤ t`, the
program's values are exactly the `x ∈ [0, 1]` with `Σ_τ (w s₀ τ / W) · max(0, x − d s₀ (t + 1 − τ)) ≤ U / W`: the set
whose largest element is the bound `q*` of Proposition 11.7(1) for the site's own weights `w s₀ τ / W` (summing to
`1`) and the bound `U / W` of part 1. So `Q*` is that `q*`. -/
theorem aged_one_site [DecidableEq ι] (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (d : ι → ℝ) (U : ℝ) (s₀ : ι)
    (hw : ∀ s τ, 0 ≤ w s τ) (hd : ∀ s, 0 ≤ d s) (hS : ∀ τ ∈ S, τ ≤ t) (hW : 0 < ∑ τ ∈ S, w s₀ τ) :
    (fun q => ∑ s, (Pi.single s₀ (1 : ℝ) : ι → ℝ) s * q s) '' agedFeasible w S t d U
      = {x | 0 ≤ x ∧ x ≤ 1 ∧ ∑ τ ∈ S, (w s₀ τ / ∑ τ' ∈ S, w s₀ τ') * max 0 (x - d s₀ * ((t + 1 - τ : ℤ) : ℝ))
          ≤ U / ∑ τ' ∈ S, w s₀ τ'} ∧
    ∑ τ ∈ S, w s₀ τ / ∑ τ' ∈ S, w s₀ τ' = 1 ∧
    agedQ w S t d U (Pi.single s₀ 1) = sSup {x | 0 ≤ x ∧ x ≤ 1 ∧
      ∑ τ ∈ S, (w s₀ τ / ∑ τ' ∈ S, w s₀ τ') * max 0 (x - d s₀ * ((t + 1 - τ : ℤ) : ℝ))
        ≤ U / ∑ τ' ∈ S, w s₀ τ'} := by
  set W := ∑ τ' ∈ S, w s₀ τ' with hWdef
  have hval : ∀ q : ι → ℝ, ∑ s, (Pi.single s₀ (1 : ℝ) : ι → ℝ) s * q s = q s₀ := by
    intro q; simp [Pi.single_apply]
  have hnorm : ∀ x, ∑ τ ∈ S, (w s₀ τ / W) * max 0 (x - d s₀ * ((t + 1 - τ : ℤ) : ℝ))
      = (∑ τ ∈ S, w s₀ τ * max 0 (x - d s₀ * ((t + 1 - τ : ℤ) : ℝ))) / W := by
    intro x; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun τ _ => by ring
  have hset : (fun q => ∑ s, (Pi.single s₀ (1 : ℝ) : ι → ℝ) s * q s) '' agedFeasible w S t d U
      = {x | 0 ≤ x ∧ x ≤ 1 ∧ ∑ τ ∈ S, (w s₀ τ / W) * max 0 (x - d s₀ * ((t + 1 - τ : ℤ) : ℝ)) ≤ U / W} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, hval, hnorm]
    rw [div_le_div_iff_of_pos_right hW]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(hq.1 s₀).1, (hq.1 s₀).2, le_trans ?_ hq.2⟩
      unfold agedCost
      exact Finset.single_le_sum (f := fun s => ∑ τ ∈ S, w s τ * max 0 (q s - d s * ((t + 1 - τ : ℤ) : ℝ)))
        (fun s _ => Finset.sum_nonneg fun τ _ => mul_nonneg (hw s τ) (le_max_left _ _)) (Finset.mem_univ s₀)
    · rintro ⟨h0, h1, hc⟩
      refine ⟨Pi.single s₀ x, ⟨fun s => ?_, ?_⟩, by simp⟩
      · by_cases hs : s = s₀
        · subst hs; simp [h0, h1]
        · simp [hs]
      · unfold agedCost
        rw [Finset.sum_eq_single s₀]
        · simpa using hc
        · intro s _ hs
          refine Finset.sum_eq_zero fun τ hτ => ?_
          rw [Pi.single_apply, ite_eq_right hs, max_eq_left, mul_zero]
          nlinarith [hd s, aged_age_nonneg t τ (hS τ hτ)]
        · simp
  refine ⟨hset, ?_, by rw [agedQ, hset]⟩
  rw [← Finset.sum_div, div_self hW.ne']

/-- **No drift is part 2 (Proposition 11.8(3)).** With every `d s = 0`, the program is part 2's: its values are
`Σ_s w' s · q s` over `q ∈ [0, 1]` with `Σ_s W s · q s ≤ U`, where `W s = Σ_τ w s τ`; with `W s > 0`, `w' ≥ 0` and
`U ≥ 0`, `Q*` is the value of the greedy vector of Proposition 11.8(2) (`Veil.Stock2.pooled_moved_sharp`). -/
theorem aged_no_drift [Nonempty ι] (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (U : ℝ) (w' : ι → ℝ)
    (hW : ∀ s, 0 < ∑ τ ∈ S, w s τ) (hw' : ∀ s, 0 ≤ w' s) (hU : 0 ≤ U) :
    agedFeasible w S t (fun _ => 0) U = {q | (∀ s, 0 ≤ q s ∧ q s ≤ 1) ∧ ∑ s, (∑ τ ∈ S, w s τ) * q s ≤ U} ∧
    ∃ lam : ℝ, 0 ≤ lam ∧ ∃ p : ι → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧ ∑ s, (∑ τ ∈ S, w s τ) * p s ≤ U ∧
      (∀ s, lam < w' s / ∑ τ ∈ S, w s τ → p s = 1) ∧ (∀ s, w' s / ∑ τ ∈ S, w s τ < lam → p s = 0) ∧
      agedQ w S t (fun _ => 0) U w' = ∑ s, w' s * p s := by
  have hset : agedFeasible w S t (fun _ => 0) U
      = {q | (∀ s, 0 ≤ q s ∧ q s ≤ 1) ∧ ∑ s, (∑ τ ∈ S, w s τ) * q s ≤ U} := by
    ext q
    simp only [agedFeasible, Set.mem_ofPred_eq, and_congr_right_iff]
    intro hq
    have : agedCost w S t (fun _ => 0) q = ∑ s, (∑ τ ∈ S, w s τ) * q s := by
      unfold agedCost
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun τ _ => by rw [zero_mul, sub_zero, max_eq_right (hq s).1]
    rw [this]
  obtain ⟨lam, hlam, p, hp, hpool, -, h1, h2, -, hopt⟩ :=
    pooled_moved_sharp (fun s => ∑ τ ∈ S, w s τ) w' U hW hw' hU
  refine ⟨hset, lam, hlam, p, hp, hpool, h1, h2, ?_⟩
  have hG : IsGreatest ((fun q => ∑ s, w' s * q s) '' agedFeasible w S t (fun _ => 0) U) (∑ s, w' s * p s) := by
    rw [hset]
    exact ⟨⟨p, ⟨hp, hpool⟩, rfl⟩, by rintro _ ⟨q, ⟨hq, hqU⟩, rfl⟩; exact hopt q hq hqU⟩
  exact hG.csSup_eq

/-- **The closed bound (Proposition 11.8(3)).** With shares `w' ≥ 0` summing to `1`, `W s = Σ_τ w s τ > 0`, `w ≥ 0`,
`d ≥ 0`, past rounds `τ ≤ t` and `U ≥ 0`:
`Q* ≤ min(1, (U + Σ_{s,τ} w s τ · d s · (t + 1 − τ)) · max_s w' s / W s)`. -/
theorem aged_closed [Nonempty ι] (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (d : ι → ℝ) (U : ℝ) (w' : ι → ℝ)
    (hw : ∀ s τ, 0 ≤ w s τ) (hd : ∀ s, 0 ≤ d s) (hS : ∀ τ ∈ S, τ ≤ t) (hU : 0 ≤ U)
    (hW : ∀ s, 0 < ∑ τ ∈ S, w s τ) (hw' : ∀ s, 0 ≤ w' s) (hw1 : ∑ s, w' s = 1) :
    agedQ w S t d U w' ≤ min 1 ((U + ∑ s, ∑ τ ∈ S, w s τ * d s * ((t + 1 - τ : ℤ) : ℝ))
      * Finset.univ.sup' Finset.univ_nonempty (fun s => w' s / ∑ τ ∈ S, w s τ)) := by
  obtain ⟨q0, hq0, -, -⟩ := aged_max_exists w S t d U w' hd hS hU
  refine csSup_le ⟨_, q0, hq0, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  set M := Finset.univ.sup' Finset.univ_nonempty (fun s => w' s / ∑ τ ∈ S, w s τ)
  refine le_min ?_ ?_
  · calc ∑ s, w' s * q s ≤ ∑ s, w' s * 1 :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hq.1 s).2 (hw' s)
      _ = 1 := by simp [hw1]
  · have hWq : ∑ s, (∑ τ ∈ S, w s τ) * q s ≤ U + ∑ s, ∑ τ ∈ S, w s τ * d s * ((t + 1 - τ : ℤ) : ℝ) := by
      have h := hq.2
      unfold agedCost at h
      have : ∑ s, (∑ τ ∈ S, w s τ) * q s
          ≤ ∑ s, ∑ τ ∈ S, (w s τ * max 0 (q s - d s * ((t + 1 - τ : ℤ) : ℝ))
              + w s τ * d s * ((t + 1 - τ : ℤ) : ℝ)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun τ _ => ?_
        have := le_max_right 0 (q s - d s * ((t + 1 - τ : ℤ) : ℝ))
        nlinarith [hw s τ]
      simp only [Finset.sum_add_distrib] at this
      linarith
    have hM0 : 0 ≤ M := le_trans (div_nonneg (hw' (Classical.arbitrary ι)) (hW _).le)
      (Finset.le_sup' (fun s => w' s / ∑ τ ∈ S, w s τ) (Finset.mem_univ _))
    calc ∑ s, w' s * q s = ∑ s, (w' s / ∑ τ ∈ S, w s τ) * ((∑ τ ∈ S, w s τ) * q s) :=
          Finset.sum_congr rfl fun s _ => by field_simp [(hW s).ne']
      _ ≤ ∑ s, M * ((∑ τ ∈ S, w s τ) * q s) := by
          refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hW s).le (hq.1 s).1)
          exact Finset.le_sup' (fun s => w' s / ∑ τ ∈ S, w s τ) (Finset.mem_univ s)
      _ = M * ∑ s, (∑ τ ∈ S, w s τ) * q s := by rw [Finset.mul_sum]
      _ ≤ M * (U + ∑ s, ∑ τ ∈ S, w s τ * d s * ((t + 1 - τ : ℤ) : ℝ)) := mul_le_mul_of_nonneg_left hWq hM0
      _ = _ := by ring

/-- The worked failover's weights: two sites of equal weight, the record at `A` (site `0`) from round `0`, one round
old at round `1`, and that at `B` (site `1`) from round `−9`, ten rounds old. -/
noncomputable def failW : Fin 2 → ℤ → ℝ := fun s τ =>
  if s = 0 then (if τ = 0 then 1 / 2 else 0) else (if τ = -9 then 1 / 2 else 0)

/-- (helper) The worked failover's pooled cost. -/
theorem fail_cost (q : Fin 2 → ℝ) :
    agedCost failW {0, -9} 0 (fun _ => 1 / 100) q
      = 1 / 2 * max 0 (q 0 - 1 / 100) + 1 / 2 * max 0 (q 1 - 1 / 10) := by
  unfold agedCost failW
  rw [Fin.sum_univ_two, Finset.sum_pair (by norm_num), Finset.sum_pair (by norm_num)]
  norm_num

/-- **The worked failover (Proposition 11.8(3), the text after it).** Two sites of equal weight, the record at `A`
one round old and at `B` ten rounds old, `U = 1/100`, a rise of at most `1/100` a round at each site. All the work
moved to `B` may carry `Q* = 3/25 = 0.12`, attained by past rates `0` at `A` and `1/50` at `B` (pooled mean exactly
`1/100`); `B`'s bound `1/50` of part 1 carried by the pooled mean age `11/2` gives `3/40 = 0.075`, below what is
attainable, so not a bound; carried by `B`'s own age `10` it gives `3/25`; with the work split evenly
`Q* = 13/200 = 0.065`, where the sites' bounds carried forward apart average `3/40`; and the closed bound of part 3
for the move to `B` is `13/100`. -/
theorem worked_failover :
    agedQ failW {0, -9} 0 (fun _ => 1 / 100) (1 / 100) (Pi.single 1 1) = 3 / 25 ∧
    (agedRamp 0 (1 / 100) 0 0 = 0 ∧ agedRamp (3 / 25) (1 / 100) 0 (-9) = 1 / 50 ∧
      agedRamp (3 / 25) (1 / 100) 0 1 = 3 / 25 ∧ (1 / 2 : ℝ) * 0 + 1 / 2 * (1 / 50) = 1 / 100) ∧
    ((1 / 100 : ℝ) / (1 / 2) + 1 / 100 * ((1 + 10) / 2) = 3 / 40 ∧ (3 / 40 : ℝ) < 3 / 25 ∧
      (1 / 100 : ℝ) / (1 / 2) + 1 / 100 * 10 = 3 / 25) ∧
    agedQ failW {0, -9} 0 (fun _ => 1 / 100) (1 / 100) (fun _ => 1 / 2) = 13 / 200 ∧
    (((1 / 100 : ℝ) / (1 / 2) + 1 / 100 * 1) + ((1 / 100) / (1 / 2) + 1 / 100 * 10)) / 2 = 3 / 40 ∧
    ((1 / 100 : ℝ) + (1 / 2 * (1 / 100) * 1 + 1 / 2 * (1 / 100) * 10)) * (1 / (1 / 2)) = 13 / 100 := by
  refine ⟨?_, ⟨by norm_num [agedRamp], by norm_num [agedRamp], by norm_num [agedRamp], by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩, ?_, by norm_num, by norm_num⟩
  · apply IsGreatest.csSup_eq
    refine ⟨⟨![0, 3 / 25], ⟨fun s => ?_, ?_⟩, ?_⟩, ?_⟩
    · fin_cases s <;> norm_num
    · rw [fail_cost]; norm_num
    · simp [Fin.sum_univ_two]
    · rintro _ ⟨q, hq, rfl⟩
      have hc := hq.2
      rw [fail_cost] at hc
      simp only [Fin.sum_univ_two, Pi.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte,
        zero_mul, zero_add, one_mul]
      have h1 := le_max_left 0 (q 0 - 1 / 100)
      have h2 := le_max_right 0 (q 1 - 1 / 10)
      linarith
  · apply IsGreatest.csSup_eq
    refine ⟨⟨![3 / 100, 1 / 10], ⟨fun s => ?_, ?_⟩, ?_⟩, ?_⟩
    · fin_cases s <;> norm_num
    · rw [fail_cost]; norm_num
    · simp [Fin.sum_univ_two]; norm_num
    · rintro _ ⟨q, hq, rfl⟩
      have hc := hq.2
      rw [fail_cost] at hc
      simp only [Fin.sum_univ_two]
      have h1 := le_max_right 0 (q 0 - 1 / 100)
      have h2 := le_max_right 0 (q 1 - 1 / 10)
      linarith

end Aged

section Worked2

/-- **The paths that bind differ by stock (Proposition 11.4(f), the example).** For every delay `D`, the most a
unit admitted `k` steps earlier can add to the first stock is `h_1(k − D)`: its maximizing landing is at the smallest
lag of the window, the dose landed as late as it can. For the second it is `h_2(k)` while `k ≤ 21`, the dose landed at
once (lag `k`, a recent dose), and `h_2(k − D)` once `k ≥ 21 + D`, landed as late as it can (an older dose); in
between, the peak `h_2(21)`. With `delay_attained`, these are the landings of the path that attains `P` for each
stock. -/
theorem worked_delay_binding (D : ℕ) :
    (∀ k, delayCharge coupledAbarEx coupledBEx D k 0 = exH1 (k - D)) ∧
    (∀ k, k ≤ 21 → delayCharge coupledAbarEx coupledBEx D k 1 = exH2 k) ∧
    (∀ k, 21 < k → k ≤ 21 + D → delayCharge coupledAbarEx coupledBEx D k 1 = exH2 21) ∧
    (∀ k, 21 + D < k → delayCharge coupledAbarEx coupledBEx D k 1 = exH2 (k - D)) := by
  obtain ⟨_, _, hd1, _, hu2, hd2, _, _⟩ := worked_delay_responses
  have e1 := slidingMax_unimodal_eq exH1 0 D (fun j hj => absurd hj (Nat.not_lt_zero j)) (fun j _ => hd1 j)
  have e2 := slidingMax_unimodal_eq exH2 21 D hu2 hd2
  refine ⟨fun k => ?_, fun k hk => ?_, fun k h1 h2 => ?_, fun k hk => ?_⟩
  · rw [(ex_charge D k).1, e1]
    split_ifs with h1 h2
    · rw [Nat.le_zero.mp h1]; simp
    · rw [show k - D = 0 by omega]
    · rfl
  · rw [(ex_charge D k).2, e2]; simp only [hk, ↓reduceIte]
  · rw [(ex_charge D k).2, e2]; simp only [show ¬ k ≤ 21 by omega, h2, ↓reduceIte]
  · rw [(ex_charge D k).2, e2]; simp only [show ¬ k ≤ 21 by omega, show ¬ k ≤ 21 + D by omega, ↓reduceIte]

/-- (helper) The first stock's charges sum in closed form: for `m` rounds past the window,
`Σ_{k < 3 + m} C_1(k; 3) = 3/10 + ((1 − (97/100)^m)/(3/100) + (1 − (93/100)^m)/(7/100))/20`. -/
theorem ex_sum_charge0 (m : ℕ) :
    ∑ k ∈ Finset.range (3 + m), delayCharge coupledAbarEx coupledBEx 3 k 0
      = 3 / 10 + ((1 - (97 / 100 : ℝ) ^ m) / (3 / 100) + (1 - (93 / 100 : ℝ) ^ m) / (7 / 100)) / 20 := by
  have hb := (worked_delay_binding 3).1
  rw [Finset.sum_range_add]
  simp only [hb, Finset.sum_range_succ, Finset.sum_range_zero, show (3 + 0 : ℕ) - 3 = 0 by rfl]
  have hx : ∀ x : ℕ, 3 + x - 3 = x := fun x => by omega
  simp only [hx]
  have g1 := geom_sum_eq (show (97 / 100 : ℝ) ≠ 1 by norm_num) m
  have g2 := geom_sum_eq (show (93 / 100 : ℝ) ≠ 1 by norm_num) m
  have : ∑ x ∈ Finset.range m, exH1 x
      = ((∑ x ∈ Finset.range m, (97 / 100 : ℝ) ^ x) + ∑ x ∈ Finset.range m, (93 / 100 : ℝ) ^ x) / 20 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]; rfl
  rw [this, g1, g2]
  norm_num [exH1]
  ring

/-- (helper) A window of an antitone nonnegative charge is at most its first window: a record of admissions
`0 ≤ e' s ≤ e`, none after step `t`, has `Σ_{s < u} e' s · C(u − 1 − s) ≤ e · Σ_{k ≤ t} C(k)`. -/
theorem window_le_first (C e' : ℕ → ℝ) (e : ℝ) (t u : ℕ) (hC : ∀ k, C (k + 1) ≤ C k) (hC0 : ∀ k, 0 ≤ C k)
    (he' : ∀ s, 0 ≤ e' s ∧ e' s ≤ e) (hz : ∀ s, t < s → e' s = 0) :
    ∑ s ∈ Finset.range u, e' s * C (u - 1 - s) ≤ e * ∑ k ∈ Finset.range (t + 1), C k := by
  have hA : Antitone C := antitone_nat_of_succ_le hC
  set n := min u (t + 1)
  have h1 : ∑ s ∈ Finset.range u, e' s * C (u - 1 - s) = ∑ s ∈ Finset.range n, e' s * C (u - 1 - s) := by
    symm
    refine Finset.sum_subset (fun s hs => by simp [n] at hs ⊢; omega) fun s hs hs' => ?_
    simp [n] at hs hs'
    rw [hz s (by omega), zero_mul]
  have he0 : 0 ≤ e := le_trans (he' 0).1 (he' 0).2
  rw [h1]
  calc ∑ s ∈ Finset.range n, e' s * C (u - 1 - s) ≤ ∑ s ∈ Finset.range n, e * C (n - 1 - s) := by
        refine Finset.sum_le_sum fun s hs => mul_le_mul (he' s).2 (hA (by simp [n] at hs ⊢; omega)) (hC0 _) he0
    _ = e * ∑ k ∈ Finset.range n, C k := by
        rw [← Finset.mul_sum, Finset.sum_range_reflect (fun k => C k) n]
    _ ≤ e * ∑ k ∈ Finset.range (t + 1), C k := by
        apply mul_le_mul_of_nonneg_left _ he0
        exact Finset.sum_le_sum_of_subset_of_nonneg (by intro k; simp [n]) fun k _ _ => hC0 k

/-- (helper) The second stock in the example's runs: any record `0 ≤ e' s ≤ e` with `e ≤ 1/2` keeps it at most
`1/2`, since `G_2(3) < 1`. -/
theorem ex_stock2_ok (e : ℝ) (e' : ℕ → ℝ) (he' : ∀ s, 0 ≤ e' s ∧ e' s ≤ e) (he : e ≤ 1 / 2) (u : ℕ) :
    delayBound coupledAbarEx coupledBEx 0 e' (fun _ => 3) u 1 ≤ coupledXEx 1 := by
  obtain ⟨hN, hNn, hAn, hw, hρ, -⟩ := worked_coupled_example
  have hb : ∀ i, 0 ≤ coupledBEx i := by intro i; fin_cases i <;> simp [coupledBEx]
  have hs := delayCharge_summable coupledNEx coupledAbarEx coupledBEx (3 / 100) 3 1 hNn hAn hN (by norm_num)
    (fun j => (hρ j).le) hb
  have hC := fun k => delayCharge_nonneg coupledAbarEx coupledBEx hAn hb 3 k 1
  have he0 : 0 ≤ e := le_trans (he' 0).1 (he' 0).2
  obtain ⟨-, hG2, -, hG2lt, -⟩ := worked_delay_rates
  rw [delayBound_empty]
  calc ∑ s ∈ Finset.range u, e' s * delayCharge coupledAbarEx coupledBEx 3 (u - 1 - s) 1
      ≤ ∑ s ∈ Finset.range u, e * delayCharge coupledAbarEx coupledBEx 3 (u - 1 - s) 1 :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (he' s).2 (hC _)
    _ = e * ∑ k ∈ Finset.range u, delayCharge coupledAbarEx coupledBEx 3 k 1 := by
        rw [← Finset.mul_sum, Finset.sum_range_reflect (fun k => delayCharge coupledAbarEx coupledBEx 3 k 1) u]
    _ ≤ e * delayG coupledAbarEx coupledBEx 3 1 :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun k _ => hC k) he0
    _ ≤ 1 / 2 * 1 := mul_le_mul he (by linarith) (by unfold delayG; exact tsum_nonneg hC) (by norm_num)
    _ = coupledXEx 1 := by simp [coupledXEx]

/-- (helper) The gate's run on a constant request `e ≤ 1/2` in the example with every delay `3`: if `n ≥ 3`
admissions keep `e · Σ_{k < n} C_1(k; 3) ≤ 1`, the gate admits the request in steps `0 … n − 1` (with each record
`P u ≤ xstar` in every round); and with `n` admissions in the record, round `n` has `P n = e Σ_{k < n} C_1(k; 3)`
on the first stock. -/
theorem ex_run (e : ℝ) (he : 0 ≤ e) (he2 : e ≤ 1 / 2) (n : ℕ)
    (hok : e * ∑ k ∈ Finset.range n, delayCharge coupledAbarEx coupledBEx 3 k 0 ≤ 1) :
    (∀ t, t < n → ∀ u i, delayBound coupledAbarEx coupledBEx 0 (fun s => if s ≤ t then e else 0) (fun _ => 3) u i
      ≤ coupledXEx i) ∧
    delayBound coupledAbarEx coupledBEx 0 (fun s => if s ≤ n then e else 0) (fun _ => 3) (n + 1) 0
      = e * ∑ k ∈ Finset.range (n + 1), delayCharge coupledAbarEx coupledBEx 3 k 0 := by
  obtain ⟨-, -, hAn, -⟩ := worked_coupled_example
  have hb : ∀ i, 0 ≤ coupledBEx i := by intro i; fin_cases i <;> simp [coupledBEx]
  have hC0 := fun k => delayCharge_nonneg coupledAbarEx coupledBEx hAn hb 3 k 0
  have hanti : ∀ k, delayCharge coupledAbarEx coupledBEx 3 (k + 1) 0 ≤ delayCharge coupledAbarEx coupledBEx 3 k 0 := by
    intro k
    obtain ⟨_, _, hd1, _⟩ := worked_delay_responses
    rw [(worked_delay_binding 3).1, (worked_delay_binding 3).1]
    have := antitone_nat_of_succ_le hd1 (show k - 3 ≤ k + 1 - 3 by omega)
    exact this
  have hrec : ∀ t s : ℕ, 0 ≤ (if s ≤ t then e else 0) ∧ (if s ≤ t then e else 0) ≤ e := by
    intro t s; split_ifs <;> simp [he]
  refine ⟨fun t ht u i => ?_, ?_⟩
  · fin_cases i
    · show delayBound coupledAbarEx coupledBEx 0 (fun s => if s ≤ t then e else 0) (fun _ => 3) u 0 ≤ coupledXEx 0
      rw [delayBound_empty]
      calc _ ≤ e * ∑ k ∈ Finset.range (t + 1), delayCharge coupledAbarEx coupledBEx 3 k 0 :=
            window_le_first _ _ e t u hanti hC0 (hrec t) (fun s hs => by simp [show ¬ s ≤ t by omega])
        _ ≤ e * ∑ k ∈ Finset.range n, delayCharge coupledAbarEx coupledBEx 3 k 0 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
              (by intro k; simp; omega) fun k _ _ => hC0 k) he
        _ ≤ 1 := hok
        _ = coupledXEx 0 := by simp [coupledXEx]
    · exact ex_stock2_ok e _ (hrec t) he2 u
  · rw [delayBound_empty, Finset.mul_sum,
      ← Finset.sum_range_reflect (fun k => e * delayCharge coupledAbarEx coupledBEx 3 k 0) (n + 1)]
    refine Finset.sum_congr rfl fun s hs => ?_
    have : s ≤ n := by have := Finset.mem_range.mp hs; omega
    simp [this]

/-- **The first refusals in the example (Proposition 11.4(f), the text after it).** With every delay `3`, from
empty, a constant request of `0.38` is admitted in the first `118` rounds (each record keeps `P ≤ xstar` in every
round) and refused in round `119`, where admitting it would put `P` on the first stock between `1.00015` and `1.00025`
(printed `1.0002`), above its threshold `1`; the path within the bounds that lands each admission where it adds most
to the first stock reaches that value there (`delay_attained`), so without a gate the stock is `1.0002`. Likewise
`0.375` is first refused in round `160` and `0.40` in round `77`. -/
theorem worked_delay_first_refusal :
    ((∀ t, t < 118 → ∀ u i, delayBound coupledAbarEx coupledBEx 0 (fun s => if s ≤ t then 19 / 50 else 0)
        (fun _ => 3) u i ≤ coupledXEx i) ∧
      coupledXEx 0 < delayBound coupledAbarEx coupledBEx 0 (fun s => if s ≤ 118 then 19 / 50 else 0)
        (fun _ => 3) 119 0 ∧
      (100015 / 100000 : ℝ) ≤ delayBound coupledAbarEx coupledBEx 0 (fun s => if s ≤ 118 then 19 / 50 else 0)
        (fun _ => 3) 119 0 ∧
      delayBound coupledAbarEx coupledBEx 0 (fun s => if s ≤ 118 then 19 / 50 else 0) (fun _ => 3) 119 0
        < 100025 / 100000) ∧
    ((∀ t, t < 159 → ∀ u i, delayBound coupledAbarEx coupledBEx 0 (fun s => if s ≤ t then 3 / 8 else 0)
        (fun _ => 3) u i ≤ coupledXEx i) ∧
      coupledXEx 0 < delayBound coupledAbarEx coupledBEx 0 (fun s => if s ≤ 159 then 3 / 8 else 0)
        (fun _ => 3) 160 0) ∧
    ((∀ t, t < 76 → ∀ u i, delayBound coupledAbarEx coupledBEx 0 (fun s => if s ≤ t then 2 / 5 else 0)
        (fun _ => 3) u i ≤ coupledXEx i) ∧
      coupledXEx 0 < delayBound coupledAbarEx coupledBEx 0 (fun s => if s ≤ 76 then 2 / 5 else 0)
        (fun _ => 3) 77 0) := by
  have x0 : coupledXEx 0 = 1 := by simp [coupledXEx]
  have s118 := ex_sum_charge0 115
  have s119 := ex_sum_charge0 116
  have s159 := ex_sum_charge0 156
  have s160 := ex_sum_charge0 157
  have s76 := ex_sum_charge0 73
  have s77 := ex_sum_charge0 74
  norm_num at s118 s119 s159 s160 s76 s77
  obtain ⟨a1, a2⟩ := ex_run (19 / 50) (by norm_num) (by norm_num) 118 (by rw [s118]; norm_num)
  obtain ⟨b1, b2⟩ := ex_run (3 / 8) (by norm_num) (by norm_num) 159 (by rw [s159]; norm_num)
  obtain ⟨c1, c2⟩ := ex_run (2 / 5) (by norm_num) (by norm_num) 76 (by rw [s76]; norm_num)
  norm_num at a2 b2 c2
  refine ⟨⟨a1, ?_, ?_, ?_⟩, ⟨b1, ?_⟩, ⟨c1, ?_⟩⟩
  · rw [x0, a2, s119]; norm_num
  · rw [a2, s119]; norm_num
  · rw [a2, s119]; norm_num
  · rw [x0, b2, s160]; norm_num
  · rw [x0, c2, s77]; norm_num

/-- **Without a gate, the stock goes to `1.0002` (Proposition 11.4(f), the text after it).** With every delay `3`,
`0.38` admitted in each of the `119` steps `0 … 118` and nothing after, there are landings within the windows,
each admission landing `0.38 · bbar` in all, landed where it adds most to the first stock, such that the path from
empty with `A = Abar` in every step has its first stock above its threshold `1` in round `119`, between `1.00015`
and `1.00025` (printed `1.0002`). -/
theorem worked_delay_ungated :
    ∃ L : ℕ → ℕ → Fin 2 → ℝ, (∀ s j m, 0 ≤ L s j m) ∧ (∀ s j, (j < s ∨ s + 3 < j) → L s j = 0) ∧
      (∀ s m, ∑ j ∈ Finset.Icc s (s + 3), L s j m = (if s ≤ 118 then 19 / 50 else 0) * coupledBEx m) ∧
      ∀ X : ℕ → Fin 2 → ℝ, X 0 = 0 →
        (∀ t, X (t + 1) = coupledAbarEx *ᵥ X t + ∑ s ∈ Finset.range (t + 1), L s t) →
        coupledXEx 0 < X 119 0 ∧ (100015 / 100000 : ℝ) ≤ X 119 0 ∧ X 119 0 < 100025 / 100000 := by
  have hb : ∀ i, 0 ≤ coupledBEx i := by intro i; fin_cases i <;> simp [coupledBEx]
  obtain ⟨L, h1, h2, h3, h4⟩ := delay_attained coupledAbarEx coupledBEx 0
    (fun s => if s ≤ 118 then (19 / 50 : ℝ) else 0) (fun _ => 3) 119 0 hb
    (fun s => by split_ifs <;> norm_num)
  have r := worked_delay_first_refusal.1.2
  refine ⟨L, h1, h2, h3, fun X hX0 hX => ?_⟩
  have hq := h4 X hX0 hX
  generalize delayBound coupledAbarEx coupledBEx 0 (fun s => if s ≤ 118 then (19 / 50 : ℝ) else 0) (fun _ => 3) 119 0 = v at r hq
  obtain ⟨r1, r2, r3⟩ := r
  refine ⟨lt_of_lt_of_eq r1 ?_, le_of_le_of_eq r2 ?_, lt_of_eq_of_lt ?_ r3⟩
  · exact hq.symm
  · exact hq.symm
  · exact hq

end Worked2

end Veil.Stock3
