/-
veil: W19, stocks of harm, third module (Section 11: Proposition 11.4(f) as restated with a charge per admission for
effects that land late, and Proposition 11.8(3), sites and ages together). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Stock3.lean` repeats every definition and statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-! ### The finite check -/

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
  sorry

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
  sorry

omit [DecidableEq ι] in
/-- **The check ends (Proposition 11.4(f)).** With `ρ > 0`, a record of admissions before step `n` and `ystar > 0`,
the tail bound falls below `ystar` at some round `u0 ≥ n`; with `delay_check_finite`, the gate's check over every
later round is a check over the rounds before `u0`. -/
theorem delay_check_ends (N : Matrix ι ι ℝ) (bbar X0bar : ι → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (ρ ystar : ℝ) (n : ℕ)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hrec : ∀ s, n ≤ s → e s = 0) (hy : 0 < ystar) :
    ∃ u0, n ≤ u0 ∧ delayTail N bbar X0bar e Δ ρ u0 ≤ ystar := by
  sorry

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
  sorry

/-- **A constant exposure from empty is admitted forever when `e G(D) ≤ xstar` (Proposition 11.4(f)).** From
`X0bar = 0` with every delay `D`, if `e · G_i(D) ≤ xstar i` for every stock, then any record of admissions
`0 ≤ e' s ≤ e` (in particular the constant `e` admitted in steps `0 … t`, for every `t`) has `P u ≤ xstar` in every
round: the gate never refuses `e`. -/
theorem delay_constant_admitted (N Abar : Matrix ι ι ℝ) (bbar xstar : ι → ℝ) (e ρ : ℝ) (D : ℕ)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) (he : 0 ≤ e)
    (hG : ∀ i, e * delayG Abar bbar D i ≤ xstar i) (e' : ℕ → ℝ) (he' : ∀ s, 0 ≤ e' s ∧ e' s ≤ e) :
    ∀ u i, delayBound Abar bbar 0 e' (fun _ => D) u i ≤ xstar i := by
  sorry

/-- **Admitted forever exactly when `e G(D) ≤ xstar` (Proposition 11.4(f)).** From `X0bar = 0` with every delay
`D`, the gate admits a constant `e ≥ 0` in every round — with the constant admitted in steps `0 … t` counted,
`P u ≤ xstar` for every `t` and `u` — exactly when `e · G_i(D) ≤ xstar i` for every stock `i`. -/
theorem delay_constant_iff (N Abar : Matrix ι ι ℝ) (bbar xstar : ι → ℝ) (e ρ : ℝ) (D : ℕ)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) (he : 0 ≤ e) :
    (∀ t u i, delayBound Abar bbar 0 (fun s => if s ≤ t then e else 0) (fun _ => D) u i ≤ xstar i) ↔
      ∀ i, e * delayG Abar bbar D i ≤ xstar i := by
  sorry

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
  sorry

/-- **With no delay the charge is the orbit of (d) (Proposition 11.4(f)).** `C(k; 0) = Abar ^ k bbar`, so `P u` is
the orbit checked in (d), and `G(0) = N bbar`, the bound of (b). -/
theorem delay_zero (N Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (ρ : ℝ) (hN : ∀ i j, 0 ≤ N i j)
    (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ) (hρw : ∀ j, ρ * coupledW N j ≤ 1)
    (hb : ∀ i, 0 ≤ bbar i) :
    (∀ k i, delayCharge Abar bbar 0 k i = ((Abar ^ k) *ᵥ bbar) i) ∧
    ∀ i, delayG Abar bbar 0 i = (N *ᵥ bbar) i := by
  sorry

end Delay

/-! ### A response that rises and then falls -/

section Unimodal

/-- The largest value of `h` over the window of lags `max(0, k − D) … k`. -/
noncomputable def slidingMax (h : ℕ → ℝ) (D k : ℕ) : ℝ :=
  (Finset.Icc (k - D) k).sup' (Finset.nonempty_Icc.mpr (Nat.sub_le k D)) h

/-- **A response that rises and then falls (Proposition 11.4(f), the example's formula).** For a nonnegative
summable `h` that rises to its peak at `p` and falls after it, the sliding maxima over windows of `D + 1` lags are
summable and `Σ_k max_{max(0,k−D) ≤ j ≤ k} h j = Σ_j h j + D · h p`: the peak repeats for `D` more rounds. -/
theorem slidingMax_unimodal (h : ℕ → ℝ) (p D : ℕ) (hs : Summable h)
    (hup : ∀ j < p, h j ≤ h (j + 1)) (hdown : ∀ j ≥ p, h (j + 1) ≤ h j) :
    Summable (fun k => slidingMax h D k) ∧ ∑' k, slidingMax h D k = ∑' j, h j + D * h p := by
  sorry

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
  sorry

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
  sorry

/-- **The folded gate's constant rate (Proposition 11.4(f), the text after it).** With `ρ > 0`, the folded charges
sum to `Σ_{k < D} C_i(k; D) + (N C(D; D))_i`. -/
theorem fold_hasSum (N Abar : Matrix ι ι ℝ) (bbar : ι → ℝ) (ρ : ℝ) (D : ℕ) (i : ι)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) :
    HasSum (fun k => foldCharge Abar bbar D k i)
      (∑ k ∈ Finset.range D, delayCharge Abar bbar D k i
        + (N *ᵥ (fun l => delayCharge Abar bbar D D l)) i) := by
  sorry

/-- **The folded gate admits a constant forever exactly at its rate (Proposition 11.4(f), the text after it).** From
`X0bar = 0` with every delay `D` and `ρ > 0`, the folded gate admits a constant `e ≥ 0` in every round exactly when
`e · (Σ_{k < D} C_i(k; D) + (N C(D; D))_i) ≤ xstar i` for every stock. -/
theorem fold_constant_iff (N Abar : Matrix ι ι ℝ) (bbar xstar : ι → ℝ) (e ρ : ℝ) (D : ℕ)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hb : ∀ i, 0 ≤ bbar i) (he : 0 ≤ e) :
    (∀ t u i, foldBound Abar bbar 0 (fun s => if s ≤ t then e else 0) (fun _ => D) u i ≤ xstar i) ↔
      ∀ i, e * (∑ k ∈ Finset.range D, delayCharge Abar bbar D k i
        + (N *ᵥ (fun l => delayCharge Abar bbar D D l)) i) ≤ xstar i := by
  sorry

end Fold

section Scalar

/-- **One stock: the charge is the whole dose until the latest round and its decay after (Proposition 11.4(f), the
text after it).** With `Abar = 1 − r_lo` and `bbar = g_hi`, `C(k; Δ) = g_hi (1 − r_lo) ^ (k − Δ)` (the exponent cut
at `0`). -/
theorem scalar_charge (r_lo g_hi : ℝ) (hr0 : 0 ≤ r_lo) (hr1 : r_lo ≤ 1) (Δ k : ℕ) (i : Unit) :
    delayCharge (Matrix.of fun _ _ : Unit => 1 - r_lo) (fun _ => g_hi) Δ k i = g_hi * (1 - r_lo) ^ (k - Δ) := by
  sorry

/-- **With one stock the gate of (f) is the register of Proposition 11.1(d) (Proposition 11.4(f), the text after
it).** For `ι = Unit`, `Abar = 1 − r_lo`, `bbar = g_hi` and `X0bar = U0`, the bound is the register:
`P t = U t + R t` (`Veil.Stock2.regU`, `regR`). Since `U + R` does not rise without admissions
(`Veil.Stock2.register_noninc`), checking `u = t` suffices, which is the gate of 11.1(d). -/
theorem scalar_is_register (r_lo g_hi U0 : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) (hr0 : 0 ≤ r_lo) (hr1 : r_lo ≤ 1) :
    delayBound (Matrix.of fun _ _ : Unit => 1 - r_lo) (fun _ => g_hi) (fun _ => U0) e Δ t ()
      = regU r_lo g_hi U0 e Δ t + regR g_hi e Δ t := by
  sorry

/-- **One stock: the most any sound gate sustains (Proposition 11.4(f), the text after it).** With `0 < r_lo ≤ 1`,
`g_hi > 0` and every delay `D`, `G(D) = g_hi (D + 1 / r_lo)`, so a constant `e ≥ 0` is admitted forever from empty
(and is the most a sound gate sustains, by `delay_constant_iff` and `delay_no_sound_gate`) exactly when
`e ≤ r_lo · xstar / (g_hi (1 + r_lo D))`. -/
theorem scalar_rate (r_lo g_hi xstar : ℝ) (D : ℕ) (hr0 : 0 < r_lo) (hr1 : r_lo ≤ 1) (hg : 0 < g_hi) :
    delayG (Matrix.of fun _ _ : Unit => 1 - r_lo) (fun _ => g_hi) D () = g_hi * (D + 1 / r_lo) ∧
    ∀ e : ℝ, e * (g_hi * (D + 1 / r_lo)) ≤ xstar ↔ e ≤ r_lo * xstar / (g_hi * (1 + r_lo * D)) := by
  sorry

end Scalar

/-! ### The worked example: two stocks, effects up to three rounds late -/

section Worked

/-- What one unit landed `j` rounds earlier adds to the first stock: `((97/100)^j + (93/100)^j)/20`. -/
noncomputable def exH1 (j : ℕ) : ℝ := ((97 / 100 : ℝ) ^ j + (93 / 100) ^ j) / 20

/-- What one unit landed `j` rounds earlier adds to the second stock: `((97/100)^j − (93/100)^j)/20`. -/
noncomputable def exH2 (j : ℕ) : ℝ := ((97 / 100 : ℝ) ^ j - (93 / 100) ^ j) / 20

/-- **The example's responses (Proposition 11.4(f), the text after it).** `Abar ^ j bbar = (h_1(j), h_2(j))`; the
first falls from `1/10`; the second is `0` at `j = 0`, rises to its peak at `j = 21` and falls after it (strictly on
both sides of the peak). -/
theorem worked_delay_responses :
    (∀ j, ((coupledAbarEx ^ j) *ᵥ coupledBEx) 0 = exH1 j ∧ ((coupledAbarEx ^ j) *ᵥ coupledBEx) 1 = exH2 j) ∧
    exH1 0 = 1 / 10 ∧ (∀ j, exH1 (j + 1) ≤ exH1 j) ∧ exH2 0 = 0 ∧
    (∀ j < 21, exH2 j ≤ exH2 (j + 1)) ∧ (∀ j ≥ 21, exH2 (j + 1) ≤ exH2 j) ∧
    exH2 20 < exH2 21 ∧ exH2 22 < exH2 21 := by
  sorry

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
  sorry

/-- **Immediate effects in the example (Proposition 11.4(f) with `D = 0`, the text after it).** `G(0) = N bbar =
(50/21, 20/21)`, a constant `e ≥ 0` is admitted forever exactly when `e ≤ 21/50 = 0.42`, the weighted gate's
`0.15 = 3/20` (`Veil.Stock2.worked_coupled_example`), and the ratio is `2.8`. -/
theorem worked_delay_immediate :
    delayG coupledAbarEx coupledBEx 0 0 = 50 / 21 ∧ delayG coupledAbarEx coupledBEx 0 1 = 20 / 21 ∧
    (∀ e : ℝ, 0 ≤ e → ((∀ i, e * delayG coupledAbarEx coupledBEx 0 i ≤ coupledXEx i) ↔ e ≤ 21 / 50)) ∧
    (21 / 50 : ℝ) / (3 / 20) = 14 / 5 := by
  sorry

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
  sorry

/-- **The schedules enumerated (the text after Proposition 11.4).** Each of `T` admissions with delay `3` has four
landing rounds, so the whole-admission schedules over horizons `1` to `6` number `4 + 16 + … + 4096 = 5,460`. The
enumeration itself is a finite check of `delay_tracks` and `delay_attained`, which hold for every schedule and every
split. -/
theorem worked_schedule_count : ∑ T ∈ Finset.Icc 1 6, 4 ^ T = 5460 ∧ 4 ^ 6 = 4096 := by
  sorry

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

/-- **The bound (Proposition 11.8(3)).** Let rates `p s τ ∈ [0, 1]` rise by at most `d s` a round at each site, and
let the aged pooled record have `Σ_{s, τ ∈ S} w s τ · p s τ ≤ U` over past rounds `τ ≤ t` with weights `w s τ ≥ 0`.
Then the next round's rates are feasible for the program, so under any shares `w'`,
`Σ_s w' s · p s (t + 1) ≤ Q*`. -/
theorem aged_bound (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (d : ι → ℝ) (U : ℝ) (w' : ι → ℝ) (p : ι → ℤ → ℝ)
    (hw : ∀ s τ, 0 ≤ w s τ) (hS : ∀ τ ∈ S, τ ≤ t) (hp : ∀ s τ, 0 ≤ p s τ ∧ p s τ ≤ 1)
    (hrise : ∀ s τ, p s (τ + 1) ≤ p s τ + d s) (hpool : ∑ s, ∑ τ ∈ S, w s τ * p s τ ≤ U) :
    ∑ s, w' s * p s (t + 1) ≤ agedQ w S t d U w' := by
  sorry

/-- The truncated ramp at a site: `max(0, q − d (t + 1 − τ))` up to round `t + 1`, and `q` after. -/
noncomputable def agedRamp (q d : ℝ) (t τ : ℤ) : ℝ :=
  if τ ≤ t + 1 then max 0 (q - d * ((t + 1 - τ : ℤ) : ℝ)) else q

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
  sorry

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
  sorry

/-- **No drift is part 2 (Proposition 11.8(3)).** With every `d s = 0`, the program is part 2's: its values are
`Σ_s w' s · q s` over `q ∈ [0, 1]` with `Σ_s W s · q s ≤ U`, where `W s = Σ_τ w s τ`; with `W s > 0`, `w' ≥ 0` and
`U ≥ 0`, `Q*` is the value of the greedy vector of Proposition 11.8(2) (`Veil.Stock2.pooled_moved_sharp`). -/
theorem aged_no_drift [Nonempty ι] (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (U : ℝ) (w' : ι → ℝ)
    (hW : ∀ s, 0 < ∑ τ ∈ S, w s τ) (hw' : ∀ s, 0 ≤ w' s) (hU : 0 ≤ U) :
    agedFeasible w S t (fun _ => 0) U = {q | (∀ s, 0 ≤ q s ∧ q s ≤ 1) ∧ ∑ s, (∑ τ ∈ S, w s τ) * q s ≤ U} ∧
    ∃ lam : ℝ, 0 ≤ lam ∧ ∃ p : ι → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧ ∑ s, (∑ τ ∈ S, w s τ) * p s ≤ U ∧
      (∀ s, lam < w' s / ∑ τ ∈ S, w s τ → p s = 1) ∧ (∀ s, w' s / ∑ τ ∈ S, w s τ < lam → p s = 0) ∧
      agedQ w S t (fun _ => 0) U w' = ∑ s, w' s * p s := by
  sorry

/-- **The closed bound (Proposition 11.8(3)).** With shares `w' ≥ 0` summing to `1`, `W s = Σ_τ w s τ > 0`, `w ≥ 0`,
`d ≥ 0`, past rounds `τ ≤ t` and `U ≥ 0`:
`Q* ≤ min(1, (U + Σ_{s,τ} w s τ · d s · (t + 1 − τ)) · max_s w' s / W s)`. -/
theorem aged_closed [Nonempty ι] (w : ι → ℤ → ℝ) (S : Finset ℤ) (t : ℤ) (d : ι → ℝ) (U : ℝ) (w' : ι → ℝ)
    (hw : ∀ s τ, 0 ≤ w s τ) (hd : ∀ s, 0 ≤ d s) (hS : ∀ τ ∈ S, τ ≤ t) (hU : 0 ≤ U)
    (hW : ∀ s, 0 < ∑ τ ∈ S, w s τ) (hw' : ∀ s, 0 ≤ w' s) (hw1 : ∑ s, w' s = 1) :
    agedQ w S t d U w' ≤ min 1 ((U + ∑ s, ∑ τ ∈ S, w s τ * d s * ((t + 1 - τ : ℤ) : ℝ))
      * Finset.univ.sup' Finset.univ_nonempty (fun s => w' s / ∑ τ ∈ S, w s τ)) := by
  sorry

/-- The worked failover's weights: two sites of equal weight, the record at `A` (site `0`) from round `0`, one round
old at round `1`, and that at `B` (site `1`) from round `−9`, ten rounds old. -/
noncomputable def failW : Fin 2 → ℤ → ℝ := fun s τ =>
  if s = 0 then (if τ = 0 then 1 / 2 else 0) else (if τ = -9 then 1 / 2 else 0)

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Worked2

end Veil.Stock3
