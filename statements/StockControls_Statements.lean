/-
veil: negative controls for `Veil.Stock`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/StockControls.lean` repeats every statement word for word.
This file was made from the proof file by replacing each proof with `sorry`.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Stock

namespace Veil.StockControls

open Veil.Stock

/-! ### Premises -/

/-- `stock_nonneg` needs recovery at most `1`: with `r t = 2` and no exposure the stock `(−1)^t` from `1` is `−1` at
round `1`. -/
theorem stock_nonneg_needs_hr :
    ¬ ∀ (S r g e : ℕ → ℝ), (∀ t, S (t + 1) = (1 - r t) * S t + g t * e t) →
      (∀ t, 0 ≤ g t) → (∀ t, 0 ≤ e t) → 0 ≤ S 0 → ∀ t, 0 ≤ S t := by
  sorry

/-- `upper_tracks` needs `S 0 ≤ U 0`: with no recovery, no exposure, the stock at `1` and the upper stock at `0`, the
stock exceeds the upper stock at round `0` (and in every round). -/
theorem upper_tracks_needs_hU0 :
    ¬ ∀ (S U r g e : ℕ → ℝ) (r_lo g_hi : ℝ),
      (∀ t, S (t + 1) = (1 - r t) * S t + g t * e t) →
      (∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e t) →
      (∀ t, r_lo ≤ r t ∧ r t ≤ 1) → (∀ t, 0 ≤ g t ∧ g t ≤ g_hi) → (∀ t, 0 ≤ e t) → 0 ≤ S 0 →
      ∀ t, S t ≤ U t := by
  sorry

/-- `upper_tracks` needs the potency bound `g t ≤ g_hi` (only `0 ≤ g t` kept): with potency `1`, bound `0`, exposure `1`
and no recovery, the stock is `t` and the upper stock `0`, so the stock exceeds it at round `1`. -/
theorem upper_tracks_needs_g_le :
    ¬ ∀ (S U r g e : ℕ → ℝ) (r_lo g_hi : ℝ),
      (∀ t, S (t + 1) = (1 - r t) * S t + g t * e t) →
      (∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e t) →
      (∀ t, r_lo ≤ r t ∧ r t ≤ 1) → (∀ t, 0 ≤ g t) → (∀ t, 0 ≤ e t) → 0 ≤ S 0 → S 0 ≤ U 0 →
      ∀ t, S t ≤ U t := by
  sorry

/-- `upper_tracks` needs the recovery bound the right way round, `r_lo ≤ r t` (only `r t ≤ 1` kept, so `r t < r_lo`
is allowed): with `r_lo = 1` the upper stock drops from `1` to `0` at once, while the true stock, with no recovery,
stays at `1`. -/
theorem upper_tracks_needs_r_lo_le :
    ¬ ∀ (S U r g e : ℕ → ℝ) (r_lo g_hi : ℝ),
      (∀ t, S (t + 1) = (1 - r t) * S t + g t * e t) →
      (∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e t) →
      (∀ t, r t ≤ 1) → (∀ t, 0 ≤ g t ∧ g t ≤ g_hi) → (∀ t, 0 ≤ e t) → 0 ≤ S 0 → S 0 ≤ U 0 →
      ∀ t, S t ≤ U t := by
  sorry

/-- `gate_keeps_below` needs the upper stock to start at most `sStar`: with full recovery (`r = r_lo = 1`) and no
exposure the gate's condition holds in every round, yet the stock starts at `2 > sStar = 1`. -/
theorem gate_keeps_below_needs_hstart :
    ¬ ∀ (S U r g e : ℕ → ℝ) (r_lo g_hi sStar : ℝ),
      (∀ t, S (t + 1) = (1 - r t) * S t + g t * e t) →
      (∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e t) →
      (∀ t, r_lo ≤ r t ∧ r t ≤ 1) → (∀ t, 0 ≤ g t ∧ g t ≤ g_hi) → (∀ t, 0 ≤ e t) → 0 ≤ S 0 → S 0 ≤ U 0 →
      (∀ t, (1 - r_lo) * U t + g_hi * e t ≤ sStar) → ∀ t, S t ≤ sStar := by
  sorry

/-- **The increment alone is not enough.** Admitting by the per-round increment, `g_hi · e t ≤ r_lo · sStar`, without
tracking the stock, with every other premise of `gate_keeps_below` but the upper stock kept, does not keep the stock at
most `sStar` after a round of exposure: from a starting stock `2` above `sStar = 1`, with `r = r_lo = 1/2`, `g = g_hi = 1`
and exposure `1/2`, the stock is `1 + (1/2)^t`, `3/2` at round `1`. (From a start at most `sStar` the increment rule
suffices: `Veil.Stock.increments_from_below`.) -/
theorem increments_not_enough :
    ¬ ∀ (S r g e : ℕ → ℝ) (r_lo g_hi sStar : ℝ),
      (∀ t, S (t + 1) = (1 - r t) * S t + g t * e t) →
      (∀ t, r_lo ≤ r t ∧ r t ≤ 1) → (∀ t, 0 ≤ g t ∧ g t ≤ g_hi) → (∀ t, 0 ≤ e t) → 0 ≤ S 0 →
      (∀ t, g_hi * e t ≤ r_lo * sStar) → ∀ t, S (t + 1) ≤ sStar := by
  sorry

/-! ### The alarm -/

/-- `alarm_margin` needs the stock below the alarm at round `0` when `τ = 0`: a constant stock `5`, alarm `0`, `v = 0`,
`d = 0`, meets every other premise and is not below `0 + 0 · (0 + 1)`. -/
theorem alarm_margin_needs_h0 :
    ¬ ∀ (S : ℕ → ℝ) (v a : ℝ) (τ d : ℕ), 0 ≤ v → (∀ t, S (t + 1) ≤ S t + v) → (∀ t, t < τ → S t < a) →
      (∀ t, τ + d ≤ t → S (t + 1) ≤ S t) → ∀ t, S t < a + v * ((d : ℝ) + 1) := by
  sorry

/-- `alarm_margin` needs exposure to stop: the stock `t`, rising by `1` a round and never stopping, with alarm `1/2`,
`τ = 1` and `d = 0`, is `2` at round `2`, above `1/2 + 1 · (0 + 1)`. -/
theorem alarm_margin_needs_hstop :
    ¬ ∀ (S : ℕ → ℝ) (v a : ℝ) (τ d : ℕ), 0 ≤ v → (∀ t, S (t + 1) ≤ S t + v) → S 0 < a →
      (∀ t, t < τ → S t < a) → ∀ t, S t < a + v * ((d : ℝ) + 1) := by
  sorry

/-- **The alarm's constant cannot be lowered.** For every `ε > 0`, the bound `a + v · (d + 1) − ε` fails: with `v = 1`,
`a = 1`, `τ = 1`, `d = 0`, the stock `1 − ε/2` at round `0` and `2 − ε/2` after it meets every premise of
`alarm_margin` and exceeds `2 − ε` at round `1`. -/
theorem alarm_margin_tight (ε : ℝ) (hε : 0 < ε) :
    ¬ ∀ (S : ℕ → ℝ) (v a : ℝ) (τ d : ℕ), 0 ≤ v → (∀ t, S (t + 1) ≤ S t + v) → S 0 < a →
      (∀ t, t < τ → S t < a) → (∀ t, τ + d ≤ t → S (t + 1) ≤ S t) →
      ∀ t, S t ≤ a + v * ((d : ℝ) + 1) - ε := by
  sorry

/-- **`alarm_chance_stopped` needs the full margin `v · (ℓ + 1)`.** On one path, with the alarm level `xStar − v · ℓ`
in place of `xStar − v · (ℓ + 1)` (every other premise kept): `v = 1/20`, `ℓ = 3`, `xStar = 1`, the path `min t 21 / 20` with its
alarm at the end of round `21` comes in time (it first exceeds `17/20` in round `18`) and reaches `21/20`
(examples/stock_gate.out, part 3). -/
theorem alarm_path_needs_full_margin :
    ¬ ∀ (X : ℕ → ℝ) (A : ℕ∞) (v xStar : ℝ) (ℓ : ℕ), 0 ≤ v → (∀ t, X (t + 1) ≤ X t + v) →
      X 0 ≤ xStar - v * (ℓ : ℝ) → (∀ t : ℕ, A ≤ t → X (t + 1) ≤ X t) →
      (∀ t : ℕ, xStar - v * (ℓ : ℝ) < X t → (∀ s, s < t → X s ≤ xStar - v * (ℓ : ℝ)) →
        A ≤ ((t + ℓ : ℕ) : ℕ∞)) →
      ∀ t, X t ≤ xStar := by
  sorry

/-- **`alarm_path` needs `R` in the margin.** With effects in flight after the cutoff and the margin
`xa + v · (ℓ + 1) ≤ xStar` that leaves out `R` (every other premise kept): `v = 1`, `ℓ = 0`, `xa = 0`, `xStar = 1`,
`R = 1`, the path `min t 2` with its alarm at the end of round `1` comes in time and reaches `2`. -/
theorem alarm_path_needs_R :
    ¬ ∀ (X : ℕ → ℝ) (A : ℕ∞) (v xa xStar R : ℝ) (ℓ : ℕ), 0 ≤ v → 0 ≤ R → xa + v * ((ℓ : ℝ) + 1) ≤ xStar →
      (∀ t, X (t + 1) ≤ X t + v) → X 0 ≤ xa → (∀ n : ℕ, A = n → ∀ s, n ≤ s → X s ≤ X n + R) →
      (∀ t : ℕ, xa < X t → (∀ s, s < t → X s ≤ xa) → A ≤ ((t + ℓ : ℕ) : ℕ∞)) →
      ∀ t, X t ≤ xStar := by
  sorry

end Veil.StockControls
