/-
veil: the remaining statements of Propositions 10.17 and 11.4 and of Section S4, and Proposition 11.7 in its sharp
form (Proposition 11.4(d)-(f) with the worked rectangle, the start and the gap; Proposition 11.7, parts 1 and 2;
Proposition 10.17(3) with divisible exposure and (4); the renewal plans of Appendix B, round 5; the optimum of the
checked instance of Section S4). STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Final.lean` repeats every definition and statement word for word.
Its helper lemmas are not stated here.
This file was made from the proof file by replacing each proof with `sorry`.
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
  sorry

/-- **The check is finite (Proposition 11.4(d)).** With `N (1 − Abar) = 1`, `N, Abar ≥ 0`, weights `w' = 1'N` and a
nonnegative state `v`, the weighted orbit `w' Abar^k v` does not rise with `k`; so once
`w' Abar^k v ≤ w i · xstar i` for every `i`, no later term `Abar^k' v`, `k' ≥ k`, exceeds `xstar`. -/
theorem coupled_check_finite (Abar N : Matrix ι ι ℝ) (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j)
    (hinv : N * (1 - Abar) = 1) (v xstar : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (k : ℕ)
    (hk : ∀ i, ∑ j, coupledW N j * (Abar ^ k *ᵥ v) j ≤ coupledW N i * xstar i) :
    (∀ m, ∑ j, coupledW N j * (Abar ^ (m + 1) *ᵥ v) j ≤ ∑ j, coupledW N j * (Abar ^ m *ᵥ v) j) ∧
    ∀ k', k ≤ k' → ∀ i, (Abar ^ k' *ᵥ v) i ≤ xstar i := by
  sorry

/-! ### Proposition 11.4(e): a rectangle, and the start -/

/-- The worst path of Proposition 11.4(e): from the start bound `u`, with the rates at their bounds and a constant
exposure `e`, `Y t = Abar^t u + Σ_{j<t} Abar^j (e · bbar)`. -/
noncomputable def worstPath (Abar : Matrix ι ι ℝ) (bbar u : ι → ℝ) (e : ℝ) (t : ℕ) : ι → ℝ :=
  Abar ^ t *ᵥ u + ∑ j ∈ Finset.range t, Abar ^ j *ᵥ (e • bbar)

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
  sorry

/-- **From empty the rectangle `z = N bbar e` is exact (Proposition 11.4(e)).** With `(1 − Abar) N = 1`,
`Abar (N (e · bbar)) + e · bbar = N (e · bbar)`; and for `e ≥ 0` and nonnegative thresholds, `N (e · bbar) ≤ xstar`
exactly when `e ≤ xstar i / g i` for every stock with `g i = (N bbar) i > 0`, that is when `e ≤ e*`. -/
theorem coupled_rectangle_from_empty (Abar N : Matrix ι ι ℝ) (bbar xstar : ι → ℝ) (e : ℝ)
    (hinv : N * (1 - Abar) = 1) (hx : ∀ i, 0 ≤ xstar i) (he : 0 ≤ e) :
    Abar *ᵥ (N *ᵥ (e • bbar)) + e • bbar = N *ᵥ (e • bbar) ∧
    ((∀ i, (N *ᵥ (e • bbar)) i ≤ xstar i) ↔ ∀ i, 0 < (N *ᵥ bbar) i → e ≤ xstar i / (N *ᵥ bbar) i) := by
  sorry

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
  sorry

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
  sorry

/-- **From empty the vector gate attains the bound of (b) (Proposition 11.4(d), last claim).** With `N (1 − Abar) = 1`,
`N, Abar, bbar ≥ 0` and `e ≥ 0`, if `N bbar e ≤ xstar` then the vector gate run from `X̄ 0 = 0` admits a constant
request `e` in every round. -/
theorem coupled_vector_gate_admits_from_empty (Abar N : Matrix ι ι ℝ) (bbar xstar : ι → ℝ) (e : ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hb : ∀ i, 0 ≤ bbar i)
    (he : 0 ≤ e) (hNe : ∀ i, (N *ᵥ (e • bbar)) i ≤ xstar i) :
    ∀ t, vectorGateAdm Abar bbar xstar 0 (fun _ => e) t = e := by
  sorry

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
  sorry

/-- **A rectangle certifies only rates safe from its start (Proposition 11.4(e)).** With `Abar ≥ 0`, if `u ≤ z`,
`z ≤ xstar` and `Abar z + e · bbar ≤ z`, the worst path from `u` stays below `z`, hence below `xstar`: the rectangle's
`e` is at most `e*(u)`. -/
theorem coupled_rectangle_le_rate (Abar : Matrix ι ι ℝ) (bbar u z xstar : ι → ℝ) (e : ℝ)
    (hA : ∀ i j, 0 ≤ Abar i j) (huz : ∀ i, u i ≤ z i)
    (hzx : ∀ i, z i ≤ xstar i) (hz : ∀ i, (Abar *ᵥ z) i + e * bbar i ≤ z i) :
    ∀ t i, worstPath Abar bbar u e t i ≤ z i ∧ worstPath Abar bbar u e t i ≤ xstar i := by
  sorry

/-- **When a rectangle certifies the whole rate (Proposition 11.4(e)).** With `N (1 − Abar) = 1` and `Abar ≥ 0`,
for `e` with `N bbar e ≤ xstar`: if `u ≤ N bbar e`, the rectangle `z = N bbar e` certifies `e` from `u` (so, at
`e = e*`, `e*(u) = e*`); and if `Abar u + e · bbar ≤ u ≤ xstar`, the rectangle `z = u` certifies `e`. -/
theorem coupled_rectangle_attains (Abar N : Matrix ι ι ℝ) (bbar u xstar : ι → ℝ) (e : ℝ)
    (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) :
    ((∀ i, (N *ᵥ (e • bbar)) i ≤ xstar i) → (∀ i, u i ≤ (N *ᵥ (e • bbar)) i) →
      ∀ t i, worstPath Abar bbar u e t i ≤ xstar i) ∧
    ((∀ i, u i ≤ xstar i) → (∀ i, (Abar *ᵥ u) i + e * bbar i ≤ u i) →
      ∀ t i, worstPath Abar bbar u e t i ≤ xstar i) := by
  sorry

/-! ### Proposition 11.4(f): effects that land later, through the weighted register -/

/-- **The weighted stock recovers at least `ρ` (Proposition 11.4(f)).** With `N (1 − Abar) = 1`, `N ≥ 0`, `0 ≤ ρ`,
`ρ · w j ≤ 1`, `0 ≤ A ≤ Abar` and `x ≥ 0` (at least one stock), there is `r ∈ [ρ, 1]` with
`w' (A x + y) = (1 − r) · w' x + w' y` for every `y`. -/
theorem coupled_weighted_recovery [Nonempty ι] (A Abar N : Matrix ι ι ℝ) (x : ι → ℝ) (ρ : ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hinv : N * (1 - Abar) = 1) (hρw : ∀ j, ρ * coupledW N j ≤ 1)
    (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ Abar i j) (hx : ∀ i, 0 ≤ x i) :
    ∃ r, ρ ≤ r ∧ r ≤ 1 ∧ ∀ y : ι → ℝ,
      ∑ i, coupledW N i * ((A *ᵥ x) i + y i) = (1 - r) * ∑ i, coupledW N i * x i + ∑ i, coupledW N i * y i := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end Coupled

/-! ## Proposition 11.7: the sharp bound by the truncated ramp -/

section Window

/-- The lower envelope of Proposition 11.7, part 1: `φ(q) = Σ_s ω s · max 0 (q − d · a_s)`, with ages
`a_s = t + 1 − s`. -/
noncomputable def windowPhi (d : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ) (q : ℝ) : ℝ :=
  ∑ s ∈ S, ω s * max 0 (q - d * ((t + 1 - s : ℤ) : ℝ))

/-- **The sharp bound (Proposition 11.7, part 1).** Let `p s ∈ [0, 1]` rise by at most `d` a round, and let weights
`ω s ≥ 0` on a finite set `S` of past rounds `s ≤ t` have `Σ_s ω s · p s ≤ U`. Then `φ(p (t + 1)) ≤ U`. -/
theorem window_sharp (p : ℤ → ℝ) (d U : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ)
    (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) (hrise : ∀ s, p (s + 1) ≤ p s + d) (hω : ∀ s ∈ S, 0 ≤ ω s)
    (hS : ∀ s ∈ S, s ≤ t) (hU : ∑ s ∈ S, ω s * p s ≤ U) :
    windowPhi d t S ω (p (t + 1)) ≤ U := by
  sorry

/-- **The sharp bound is attained (Proposition 11.7, part 1).** For `d ≥ 0` and any `q ∈ [0, 1]` with `φ(q) ≤ U`,
the truncated ramp `p s = max 0 (q − d (t + 1 − s))` for `s ≤ t + 1`, and `q` after, meets every premise and has
`p (t + 1) = q`. -/
theorem window_sharp_attained (d U q : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ) (hd : 0 ≤ d)
    (hq : 0 ≤ q ∧ q ≤ 1) (hS : ∀ s ∈ S, s ≤ t) (hφ : windowPhi d t S ω q ≤ U) :
    ∃ p : ℤ → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧ (∀ s, p (s + 1) ≤ p s + d) ∧
      ∑ s ∈ S, ω s * p s ≤ U ∧ p (t + 1) = q := by
  sorry

/-- **The largest `q` exists (Proposition 11.7, part 1).** For `d ≥ 0`, `ω ≥ 0` on rounds `s ≤ t` and `U ≥ 0`, the
`q ∈ [0, 1]` with `φ(q) ≤ U` form an interval `[0, q*]`: `q*` exists, and every `q ∈ [0, q*]` has `φ(q) ≤ U`. Every
path that meets the premises of `window_sharp` has `p (t + 1) ≤ q*`. -/
theorem window_sharp_max_exists (d U : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ) (hd : 0 ≤ d)
    (hω : ∀ s ∈ S, 0 ≤ ω s) (hS : ∀ s ∈ S, s ≤ t) (hU : 0 ≤ U) :
    ∃ qs, IsGreatest {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ windowPhi d t S ω q ≤ U} qs ∧
      (∀ q, 0 ≤ q → q ≤ qs → windowPhi d t S ω q ≤ U) ∧
      ∀ p : ℤ → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) → (∀ s, p (s + 1) ≤ p s + d) →
        ∑ s ∈ S, ω s * p s ≤ U → p (t + 1) ≤ qs := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **Divisible exposure, the charges (Proposition 10.17(3)).** With `K > 0` and `r ≥ 0`, a record that reaches
`N ≤ E0 + P + D` from `y` units adding `D ≤ K · y` draws has charges `r · y` of at least `r (N − E0 − P) / K`. -/
theorem afford_charge_divisible (E0 P D N : ℕ) (K y r : ℝ) (hK : 0 < K) (hr : 0 ≤ r)
    (hdraws : (D : ℝ) ≤ K * y) (hreach : N ≤ E0 + P + D) :
    r * (((N : ℝ) - E0 - P) / K) ≤ r * y := by
  sorry

/-- **Whole and divisible exposure (Proposition 10.17(3), examples/renewal_designs.py part E).** At `B = 1/2`,
`r = 1` and `K = 2`, whole units buy `K ⌊B / r⌋ = 0` draws and divisible exposure `⌊K B / r⌋ = 1`. -/
theorem worked_divisible : 2 * ⌊(1 / 2 : ℝ) / 1⌋₊ = 0 ∧ ⌊(2 : ℝ) * (1 / 2) / 1⌋₊ = 1 := by
  sorry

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
  sorry

/-- **The fixed-look plan is such a plan (Proposition 10.17(4), Appendix B round 5).** Grading `n` plants once and
renewing when at most `k` pass is the plan with `cert h = 1` when at most `k` of the record `h` pass; for every
`β > δc`, if it is valid at level `δc` above `x < 1`, then it renews with chance below `β` at every rate in some
interval `(x − η, x]`. -/
theorem fixed_look_not_uniform (n k : ℕ) (x δc β : ℝ) (hx : x < 1) (hβ : δc < β)
    (hvalid : ∀ v, x < v → v ≤ 1 →
      planChance n (fun h => if (Finset.univ.filter (fun i => h i = true)).card ≤ k then 1 else 0) v ≤ δc) :
    ∃ η > 0, ∀ v, x - η < v → v ≤ x →
      planChance n (fun h => if (Finset.univ.filter (fun i => h i = true)).card ≤ k then 1 else 0) v < β := by
  sorry

/-! ### The binomial chance of a fixed-look plan, and the worked plans of Appendix B, round 5 -/

/-- `P_v(X ≤ k)` for `X` binomial with `n` trials of chance `v`: the chance that a fixed-look plan of `n` plants
with cutoff `k` renews when each plant passes with chance `v`. Irreducible, so that elaboration never unfolds it. -/
@[irreducible] noncomputable def binCdf (n k : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * v ^ j * (1 - v) ^ (n - j)

/-- (helper) `P_v(X < m)`. -/
noncomputable def binBelow (n m : ℕ) (v : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (n.choose j : ℝ) * v ^ j * (1 - v) ^ (n - j)

/-- **The renewal chance falls as the pass chance rises (Proposition 10.17(4), Appendix B round 5).**
`v ↦ P_v(X ≤ k) = Σ_{j ≤ k} C(n, j) v^j (1 − v)^(n − j)` does not rise on `[0, 1]`; so a fixed-look plan with
`P_{p0}(X ≤ k) ≤ α` is valid at level `α` for the bound `p0`: its chance of renewing is at most `α` at every rate
`v ≥ p0`. -/
theorem binom_cdf_antitoneOn (n k : ℕ) : AntitoneOn (fun v : ℝ =>
    ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * v ^ j * (1 - v) ^ (n - j)) (Set.Icc 0 1) := by
  sorry

/-- (helper) The binomial terms in integers, by the recurrence `t (j + 1) = t j (n − j) a / ((j + 1) c)`: from step
`j` with term `t` and running sum `s`, `f` more steps. -/
def binAcc (n a c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s => s
  | f + 1, j, t, s => binAcc n a c f (j + 1) (t * (n - j) * a / ((j + 1) * c)) (s + t)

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
  sorry

/-- **The two plans are valid at `1/80000` for the bound `47/500` (Appendix B, round 5).** Their renewal chance is at
most `1/80000` at every pass chance `v ∈ [47/500, 1]`, since it falls as the pass chance rises. -/
theorem worked_renewal_valid :
    (∀ v : ℝ, 47 / 500 ≤ v → v ≤ 1 → binCdf 1080 63 v ≤ 1 / 80000) ∧
    (∀ v : ℝ, 47 / 500 ≤ v → v ≤ 1 → binCdf 12384 1029 v ≤ 1 / 80000) := by
  sorry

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

/-- **The least plans (Appendix B, round 5, examples/renewal_designs.py part B).** No fixed-look plan of fewer
plants does as well: for every `n < 1080` and every cutoff `k` with renewal chance at most `1/80000` at `47/500`, the
plan renews with chance below `9/10` at `1/20`; and for every `n < 12384` and every such cutoff, below `9/10` at
`2/25`. With `worked_renewal_plans`, `(1080, 63)` and `(12384, 1029)` are the least such plans. -/
theorem worked_renewal_least :
    (∀ n < 1080, ∀ k, binCdf n k (47 / 500) ≤ 1 / 80000 → binCdf n k (1 / 20) < 9 / 10) ∧
    (∀ n < 12384, ∀ k, binCdf n k (47 / 500) ≤ 1 / 80000 → binCdf n k (2 / 25) < 9 / 10) := by
  sorry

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
  sorry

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
  sorry

end Sweep

end Veil.Final
