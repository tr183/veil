/-
veil: negative controls for `Veil.Stock`. PROOFS, 4 December 2026.
The statements are those of statements/StockControls_Statements.lean, word for word. The statements file was made
from this module by replacing each proof with `sorry`. The proofs are checked here: the word-for-word check, a build,
the axiom audit and a replay.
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
  intro H
  have := H (fun t => (-1 : ℝ) ^ t) (fun _ => 2) (fun _ => 0) (fun _ => 0)
    (fun t => by show (-1 : ℝ) ^ (t + 1) = (1 - 2) * (-1 : ℝ) ^ t + 0 * 0; ring)
    (fun _ => le_refl _) (fun _ => le_refl _) (by norm_num) 1
  norm_num at this

/-- `upper_tracks` needs `S 0 ≤ U 0`: with no recovery, no exposure, the stock at `1` and the upper stock at `0`, the
stock exceeds the upper stock at round `0` (and in every round). -/
theorem upper_tracks_needs_hU0 :
    ¬ ∀ (S U r g e : ℕ → ℝ) (r_lo g_hi : ℝ),
      (∀ t, S (t + 1) = (1 - r t) * S t + g t * e t) →
      (∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e t) →
      (∀ t, r_lo ≤ r t ∧ r t ≤ 1) → (∀ t, 0 ≤ g t ∧ g t ≤ g_hi) → (∀ t, 0 ≤ e t) → 0 ≤ S 0 →
      ∀ t, S t ≤ U t := by
  intro H
  have := H (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => le_refl _) (by norm_num) 0
  norm_num at this

/-- `upper_tracks` needs the potency bound `g t ≤ g_hi` (only `0 ≤ g t` kept): with potency `1`, bound `0`, exposure `1`
and no recovery, the stock is `t` and the upper stock `0`, so the stock exceeds it at round `1`. -/
theorem upper_tracks_needs_g_le :
    ¬ ∀ (S U r g e : ℕ → ℝ) (r_lo g_hi : ℝ),
      (∀ t, S (t + 1) = (1 - r t) * S t + g t * e t) →
      (∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e t) →
      (∀ t, r_lo ≤ r t ∧ r t ≤ 1) → (∀ t, 0 ≤ g t) → (∀ t, 0 ≤ e t) → 0 ≤ S 0 → S 0 ≤ U 0 →
      ∀ t, S t ≤ U t := by
  intro H
  have := H (fun t => (t : ℝ)) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) 0 0
    (fun t => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (by norm_num) (by norm_num) 1
  norm_num at this

/-- `upper_tracks` needs the recovery bound the right way round, `r_lo ≤ r t` (only `r t ≤ 1` kept, so `r t < r_lo`
is allowed): with `r_lo = 1` the upper stock drops from `1` to `0` at once, while the true stock, with no recovery,
stays at `1`. -/
theorem upper_tracks_needs_r_lo_le :
    ¬ ∀ (S U r g e : ℕ → ℝ) (r_lo g_hi : ℝ),
      (∀ t, S (t + 1) = (1 - r t) * S t + g t * e t) →
      (∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e t) →
      (∀ t, r t ≤ 1) → (∀ t, 0 ≤ g t ∧ g t ≤ g_hi) → (∀ t, 0 ≤ e t) → 0 ≤ S 0 → S 0 ≤ U 0 →
      ∀ t, S t ≤ U t := by
  intro H
  have := H (fun _ => 1) (fun t => if t = 0 then 1 else 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 1 0
    (fun _ => by norm_num) (fun _ => by simp) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => le_refl _) (by norm_num) (by simp) 1
  norm_num at this

/-- `gate_keeps_below` needs the upper stock to start at most `sStar`: with full recovery (`r = r_lo = 1`) and no
exposure the gate's condition holds in every round, yet the stock starts at `2 > sStar = 1`. -/
theorem gate_keeps_below_needs_hstart :
    ¬ ∀ (S U r g e : ℕ → ℝ) (r_lo g_hi sStar : ℝ),
      (∀ t, S (t + 1) = (1 - r t) * S t + g t * e t) →
      (∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e t) →
      (∀ t, r_lo ≤ r t ∧ r t ≤ 1) → (∀ t, 0 ≤ g t ∧ g t ≤ g_hi) → (∀ t, 0 ≤ e t) → 0 ≤ S 0 → S 0 ≤ U 0 →
      (∀ t, (1 - r_lo) * U t + g_hi * e t ≤ sStar) → ∀ t, S t ≤ sStar := by
  intro H
  have := H (fun t => if t = 0 then 2 else 0) (fun t => if t = 0 then 2 else 0) (fun _ => 1) (fun _ => 0)
    (fun _ => 0) 1 0 1 (fun _ => by simp) (fun _ => by simp) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => le_refl _) (by norm_num) (by simp) (fun _ => by norm_num) 0
  norm_num at this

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
  intro H
  have := H (fun t => 1 + (1 / 2 : ℝ) ^ t) (fun _ => 1 / 2) (fun _ => 1) (fun _ => 1 / 2) (1 / 2) 1 1
    (fun t => by
      show 1 + (1 / 2 : ℝ) ^ (t + 1) = (1 - 1 / 2) * (1 + (1 / 2 : ℝ) ^ t) + 1 * (1 / 2)
      ring)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (by positivity)
    (fun _ => by norm_num) 0
  norm_num at this

/-! ### The alarm -/

/-- `alarm_margin` needs the stock below the alarm at round `0` when `τ = 0`: a constant stock `5`, alarm `0`, `v = 0`,
`d = 0`, meets every other premise and is not below `0 + 0 · (0 + 1)`. -/
theorem alarm_margin_needs_h0 :
    ¬ ∀ (S : ℕ → ℝ) (v a : ℝ) (τ d : ℕ), 0 ≤ v → (∀ t, S (t + 1) ≤ S t + v) → (∀ t, t < τ → S t < a) →
      (∀ t, τ + d ≤ t → S (t + 1) ≤ S t) → ∀ t, S t < a + v * ((d : ℝ) + 1) := by
  intro H
  have := H (fun _ => 5) 0 0 0 0 (le_refl _) (fun _ => by norm_num) (fun t ht => absurd ht (Nat.not_lt_zero t))
    (fun _ _ => le_refl _) 0
  norm_num at this

/-- `alarm_margin` needs exposure to stop: the stock `t`, rising by `1` a round and never stopping, with alarm `1/2`,
`τ = 1` and `d = 0`, is `2` at round `2`, above `1/2 + 1 · (0 + 1)`. -/
theorem alarm_margin_needs_hstop :
    ¬ ∀ (S : ℕ → ℝ) (v a : ℝ) (τ d : ℕ), 0 ≤ v → (∀ t, S (t + 1) ≤ S t + v) → S 0 < a →
      (∀ t, t < τ → S t < a) → ∀ t, S t < a + v * ((d : ℝ) + 1) := by
  intro H
  have := H (fun t => (t : ℝ)) 1 (1 / 2) 1 0 (by norm_num) (fun _ => by norm_num) (by norm_num)
    (fun t ht => by
      have h : t = 0 := by omega
      subst h
      norm_num) 2
  norm_num at this

/-- **The alarm's constant cannot be lowered.** For every `ε > 0`, the bound `a + v · (d + 1) − ε` fails: with `v = 1`,
`a = 1`, `τ = 1`, `d = 0`, the stock `1 − ε/2` at round `0` and `2 − ε/2` after it meets every premise of
`alarm_margin` and exceeds `2 − ε` at round `1`. -/
theorem alarm_margin_tight (ε : ℝ) (hε : 0 < ε) :
    ¬ ∀ (S : ℕ → ℝ) (v a : ℝ) (τ d : ℕ), 0 ≤ v → (∀ t, S (t + 1) ≤ S t + v) → S 0 < a →
      (∀ t, t < τ → S t < a) → (∀ t, τ + d ≤ t → S (t + 1) ≤ S t) →
      ∀ t, S t ≤ a + v * ((d : ℝ) + 1) - ε := by
  intro H
  have := H (fun t => if t = 0 then 1 - ε / 2 else 2 - ε / 2) 1 1 1 0 (by norm_num)
    (fun t => by
      show (if t + 1 = 0 then 1 - ε / 2 else 2 - ε / 2) ≤ (if t = 0 then 1 - ε / 2 else 2 - ε / 2) + 1
      split_ifs <;> linarith)
    (by simp; linarith)
    (fun t ht => by
      have h : t = 0 := by omega
      subst h
      simp
      linarith)
    (fun t ht => by
      show (if t + 1 = 0 then 1 - ε / 2 else 2 - ε / 2) ≤ (if t = 0 then 1 - ε / 2 else 2 - ε / 2)
      split_ifs <;> linarith) 1
  norm_num at this
  linarith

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
  intro H
  have := H (fun t => ((min t 21 : ℕ) : ℝ) / 20) 21 (1 / 20) 1 3 (by norm_num)
    (fun t => by
      have h : ((min (t + 1) 21 : ℕ) : ℝ) ≤ ((min t 21 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show min (t + 1) 21 ≤ min t 21 + 1 by omega)
      show ((min (t + 1) 21 : ℕ) : ℝ) / 20 ≤ ((min t 21 : ℕ) : ℝ) / 20 + 1 / 20
      linarith)
    (by norm_num)
    (fun t ht => by
      have ht' : 21 ≤ t := by exact_mod_cast ht
      have h : ((min (t + 1) 21 : ℕ) : ℝ) ≤ ((min t 21 : ℕ) : ℝ) := by
        exact_mod_cast (show min (t + 1) 21 ≤ min t 21 by omega)
      show ((min (t + 1) 21 : ℕ) : ℝ) / 20 ≤ ((min t 21 : ℕ) : ℝ) / 20
      linarith)
    (fun t ht _ => by
      have h1 : (17 : ℝ) < ((min t 21 : ℕ) : ℝ) := by
        have : (1 : ℝ) - 1 / 20 * ((3 : ℕ) : ℝ) < ((min t 21 : ℕ) : ℝ) / 20 := ht
        norm_num at this
        linarith
      have h2 : 17 < min t 21 := by exact_mod_cast h1
      exact_mod_cast (show 21 ≤ t + 3 by omega))
    21
  rw [show min 21 21 = 21 by omega] at this
  norm_num at this

/-- **`alarm_path` needs `R` in the margin.** With effects in flight after the cutoff and the margin
`xa + v · (ℓ + 1) ≤ xStar` that leaves out `R` (every other premise kept): `v = 1`, `ℓ = 0`, `xa = 0`, `xStar = 1`,
`R = 1`, the path `min t 2` with its alarm at the end of round `1` comes in time and reaches `2`. -/
theorem alarm_path_needs_R :
    ¬ ∀ (X : ℕ → ℝ) (A : ℕ∞) (v xa xStar R : ℝ) (ℓ : ℕ), 0 ≤ v → 0 ≤ R → xa + v * ((ℓ : ℝ) + 1) ≤ xStar →
      (∀ t, X (t + 1) ≤ X t + v) → X 0 ≤ xa → (∀ n : ℕ, A = n → ∀ s, n ≤ s → X s ≤ X n + R) →
      (∀ t : ℕ, xa < X t → (∀ s, s < t → X s ≤ xa) → A ≤ ((t + ℓ : ℕ) : ℕ∞)) →
      ∀ t, X t ≤ xStar := by
  intro H
  have := H (fun t => ((min t 2 : ℕ) : ℝ)) 1 1 0 1 1 0 (by norm_num) (by norm_num) (by norm_num)
    (fun t => by
      show ((min (t + 1) 2 : ℕ) : ℝ) ≤ ((min t 2 : ℕ) : ℝ) + 1
      exact_mod_cast (show min (t + 1) 2 ≤ min t 2 + 1 by omega))
    (by norm_num)
    (fun n hn s _ => by
      have h1 : n = 1 := by exact_mod_cast hn.symm
      subst h1
      show ((min s 2 : ℕ) : ℝ) ≤ ((min 1 2 : ℕ) : ℝ) + 1
      rw [show min 1 2 = 1 by omega]
      exact_mod_cast (show min s 2 ≤ 1 + 1 by omega))
    (fun t ht _ => by
      have h1 : (0 : ℝ) < ((min t 2 : ℕ) : ℝ) := ht
      have h2 : 0 < min t 2 := by exact_mod_cast h1
      exact_mod_cast (show 1 ≤ t + 0 by omega))
    2
  rw [show min 2 2 = 2 by omega] at this
  norm_num at this

end Veil.StockControls
