/-
veil: release 42, a stock fed from outside (Proposition 11.14). STATEMENTS, 7 December 2026.
Every proof here is `sorry`. The proof file `Veil/OutsideStock.lean` repeats every statement word for word. This file was
made from the proof file by replacing each proof with `sorry`.
The stock of Proposition 11.4 with an inflow the gate does not see: `X (t+1) = (1 − ϱ t) X t + ν t e t + w t`, with
`ϱ t ≥ r` the share that recovers, `ν t ≤ ν̄` the stock a unit of admitted exposure adds, `e t ≥ 0` the exposure
admitted, and `0 ≤ w t ≤ w̄ t` what routes outside the bottleneck add. The gate keeps the upper stock
`X̄ (t+1) = (1 − r) X̄ t + ν̄ e t + w̄ t` and admits a round's exposure only if `X̄` then stays at most `x*`. Part A: if
`w̄ t ≤ r x*` in every round, the gate keeps `0 ≤ X ≤ X̄ ≤ x*` on every path, and a constant request `e` with
`ν̄ e + w̄ ≤ r x*` is admitted in every round. Part B: if what the stock gets in every round is at least `w` with
`w > r x*` and `x* ≥ 0`, the stock exceeds `x*` in some round, whatever is admitted and with recovery `r ≤ 1` or none;
from an empty start it is at least `w (1 − (1 − r)^t)/r` in round `t` when `r > 0`. Part C: if the inflow is at least
`w₀ ρ^t` with `w₀ > 0` and `ρ > 1`, the stock exceeds `x*` in every round from some round on, whatever is admitted
and however fast the stock recovers; the bound `w̄₀ ρ^t` stays within `r x*` exactly in the rounds at or below
`log(r x*/w̄₀)/log ρ`. Part D, worked: with `x* = 1`, `ν̄ = 1/10` and `r = 1/20`, an inflow bound of `1/50` leaves
`3/10` a round, against `1/2` with none; and `2^2 < 5 < 2^3`, so an inflow of `1/100` that doubles every `D` rounds
leaves no room after between `2D` and `3D` rounds.
-/
import Mathlib

open scoped BigOperators
open Filter Topology

namespace Veil.OutsideStock

noncomputable section

/-! ## A. The gate, with an inflow it does not see -/

/-- **The gate keeps the stock below its threshold while the inflow fits the recovery (A1).** Let `r ≤ 1`, and in
every round `r ≤ ϱ t ≤ 1`, `0 ≤ ν t ≤ ν̄`, `e t ≥ 0` and `0 ≤ w t ≤ w̄ t ≤ r x*`. Let the stock and the upper stock
follow `X (t+1) = (1 − ϱ t) X t + ν t e t + w t` and `X̄ (t+1) = (1 − r) X̄ t + ν̄ e t + w̄ t` from
`0 ≤ X 0 ≤ X̄ 0 ≤ x*`, and let the gate admit exposure in a round (`e t > 0`) only if `X̄ (t+1) ≤ x*`. Then
`0 ≤ X t ≤ X̄ t ≤ x*` in every round. -/
theorem gate_with_inflow (X Xb ϱ ν e w wb : ℕ → ℝ) (r nb xs : ℝ) (hr1 : r ≤ 1)
    (hϱ : ∀ t, r ≤ ϱ t ∧ ϱ t ≤ 1) (hν : ∀ t, 0 ≤ ν t ∧ ν t ≤ nb) (he : ∀ t, 0 ≤ e t)
    (hw : ∀ t, 0 ≤ w t ∧ w t ≤ wb t) (hroom : ∀ t, wb t ≤ r * xs)
    (hX : ∀ t, X (t + 1) = (1 - ϱ t) * X t + ν t * e t + w t)
    (hXb : ∀ t, Xb (t + 1) = (1 - r) * Xb t + nb * e t + wb t)
    (h0 : 0 ≤ X 0) (h0b : X 0 ≤ Xb 0) (hstart : Xb 0 ≤ xs)
    (hgate : ∀ t, 0 < e t → Xb (t + 1) ≤ xs) :
    ∀ t, 0 ≤ X t ∧ X t ≤ Xb t ∧ Xb t ≤ xs := by
  sorry

/-- **A constant request the inflow leaves room for is admitted forever (A2).** If `r ≤ 1`, the upper stock is at most
`x*` and `ν̄ e + w̄ ≤ r x*`, the upper stock after admitting `e` with the inflow bound `w̄` is still at most `x*`; so
the gate of A1 admits such a request in every round. -/
theorem steady_with_inflow (r nb xs e wb Xb : ℝ) (hr1 : r ≤ 1) (hXb : Xb ≤ xs) (hroom : nb * e + wb ≤ r * xs) :
    (1 - r) * Xb + nb * e + wb ≤ xs := by
  sorry

/-! ## B. An inflow beyond the recovery -/

/-- (helper) A stock that gets at least `w` a round and keeps at least the share `1 − r ≥ 0` of itself is at least
`w ∑_{k<t} (1 − r)^k` in round `t`, from a start that is not negative. -/
theorem stock_ge_geom (X : ℕ → ℝ) (r w : ℝ) (hr1 : r ≤ 1) (hX0 : 0 ≤ X 0)
    (hstep : ∀ t, (1 - r) * X t + w ≤ X (t + 1)) : ∀ t, w * ∑ k ∈ Finset.range t, (1 - r) ^ k ≤ X t := by
  sorry

/-- **From an empty start (B1).** With `0 < r ≤ 1`, a stock that gets at least `w` a round and keeps at least the
share `1 − r` of itself is at least `w (1 − (1 − r)^t)/r` in round `t`, from a start that is not negative. -/
theorem stock_ge_closed (X : ℕ → ℝ) (r w : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hX0 : 0 ≤ X 0)
    (hstep : ∀ t, (1 - r) * X t + w ≤ X (t + 1)) (t : ℕ) : w * (1 - (1 - r) ^ t) / r ≤ X t := by
  sorry

/-- **An inflow beyond the recovery breaks every gate (B2).** Let `0 ≤ r ≤ 1` and `x* ≥ 0`. If a stock that is never
negative at the start gets at least `w` in every round and keeps at least the share `1 − r` of itself, and
`w > r x*`, then it exceeds `x*` in some round: whatever the gate admits, since admitted exposure only adds, and with
no recovery (`r = 0`) for every `w > 0`. -/
theorem outside_breaks (X : ℕ → ℝ) (r w xs : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hxs : 0 ≤ xs) (hX0 : 0 ≤ X 0)
    (hstep : ∀ t, (1 - r) * X t + w ≤ X (t + 1)) (hw : r * xs < w) : ∃ t, xs < X t := by
  sorry

/-! ## C. An inflow that grows with efficiency -/

/-- **A growing inflow takes the stock past its threshold for good (C1).** If the stock of round `t + 1` is at least
what routes outside add in round `t` (as it is when the stock, its recovered share and the admitted exposure are
never negative), and that inflow is at least `w₀ ρ^t` with `w₀ > 0` and `ρ > 1`, then for every `x*` there is a round
from which every round's stock exceeds `x*`, whatever the gate admits and however fast the stock recovers. -/
theorem growing_inflow_breaks (X w : ℕ → ℝ) (w₀ ρ xs : ℝ) (hw₀ : 0 < w₀) (hρ : 1 < ρ)
    (hgrow : ∀ t, w₀ * ρ ^ t ≤ w t) (hX : ∀ t, w t ≤ X (t + 1)) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → xs < X t := by
  sorry

/-- **The round at which the room runs out (C2).** With `w̄₀ > 0`, `r x* > 0` and `ρ > 1`, the inflow bound
`w̄₀ ρ^t` stays within the recovery `r x*`, so that A1 applies in round `t`, exactly when
`t ≤ log(r x*/w̄₀)/log ρ`. -/
theorem room_iff (wb₀ ρ rxs : ℝ) (t : ℕ) (hw : 0 < wb₀) (hK : 0 < rxs) (hρ : 1 < ρ) :
    wb₀ * ρ ^ t ≤ rxs ↔ (t : ℝ) ≤ Real.log (rxs / wb₀) / Real.log ρ := by
  sorry

/-! ## D. Worked -/

/-- **The worked stock with an inflow (D1).** With `x* = 1`, `ν̄ = 1/10` and `r = 1/20`, the constant request the gate
admits forever is `(r x* − w̄)/ν̄`: `1/2` with no inflow, `3/10` with an inflow bound of `1/50`, and `0` at `1/20`.
And `2^2 < 5 < 2^3`: an inflow bound of `1/100` that doubles every `D` rounds passes `r x* = 1/20` after between
`2D` and `3D` rounds. -/
theorem worked_inflow :
    ((1 : ℝ) / 20 * 1 - 0) / (1 / 10) = 1 / 2 ∧ ((1 : ℝ) / 20 * 1 - 1 / 50) / (1 / 10) = 3 / 10 ∧
      ((1 : ℝ) / 20 * 1 - 1 / 20) / (1 / 10) = 0 ∧ (1 / 20 : ℝ) / (1 / 100) = 5 ∧
      (2 : ℝ) ^ 2 < 5 ∧ (5 : ℝ) < 2 ^ 3 := by
  sorry

end

end Veil.OutsideStock
