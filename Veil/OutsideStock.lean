/-
veil: release 42, a stock fed from outside (Proposition 11.14). PROOFS, 7 December 2026.
The statements are those of statements/OutsideStock_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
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
  intro t
  induction t with
  | zero => exact ⟨h0, h0b, hstart⟩
  | succ t ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih
    obtain ⟨hϱ1, hϱ2⟩ := hϱ t
    obtain ⟨hν1, hν2⟩ := hν t
    obtain ⟨hw1, hw2⟩ := hw t
    have he0 := he t
    have hrec : 0 ≤ 1 - ϱ t := by linarith
    have hr' : 0 ≤ 1 - r := by linarith
    have hpos : 0 ≤ X (t + 1) := by
      rw [hX t]
      have := mul_nonneg hrec ih0
      have := mul_nonneg hν1 he0
      linarith
    have hup : X (t + 1) ≤ Xb (t + 1) := by
      rw [hX t, hXb t]
      have a1 : (1 - ϱ t) * X t ≤ (1 - r) * X t := mul_le_mul_of_nonneg_right (by linarith) ih0
      have a2 : (1 - r) * X t ≤ (1 - r) * Xb t := mul_le_mul_of_nonneg_left ih1 hr'
      have a3 : ν t * e t ≤ nb * e t := mul_le_mul_of_nonneg_right hν2 he0
      linarith
    have hbelow : Xb (t + 1) ≤ xs := by
      rcases lt_or_eq_of_le he0 with hpos' | hzero
      · exact hgate t hpos'
      · rw [hXb t, ← hzero, mul_zero, add_zero]
        have a1 : (1 - r) * Xb t ≤ (1 - r) * xs := mul_le_mul_of_nonneg_left ih2 hr'
        have a2 := hroom t
        linarith
    exact ⟨hpos, hup, hbelow⟩

/-- **A constant request the inflow leaves room for is admitted forever (A2).** If `r ≤ 1`, the upper stock is at most
`x*` and `ν̄ e + w̄ ≤ r x*`, the upper stock after admitting `e` with the inflow bound `w̄` is still at most `x*`; so
the gate of A1 admits such a request in every round. -/
theorem steady_with_inflow (r nb xs e wb Xb : ℝ) (hr1 : r ≤ 1) (hXb : Xb ≤ xs) (hroom : nb * e + wb ≤ r * xs) :
    (1 - r) * Xb + nb * e + wb ≤ xs := by
  have a1 : (1 - r) * Xb ≤ (1 - r) * xs := mul_le_mul_of_nonneg_left hXb (by linarith)
  linarith

/-! ## B. An inflow beyond the recovery -/

/-- (helper) A stock that gets at least `w` a round and keeps at least the share `1 − r ≥ 0` of itself is at least
`w ∑_{k<t} (1 − r)^k` in round `t`, from a start that is not negative. -/
theorem stock_ge_geom (X : ℕ → ℝ) (r w : ℝ) (hr1 : r ≤ 1) (hX0 : 0 ≤ X 0)
    (hstep : ∀ t, (1 - r) * X t + w ≤ X (t + 1)) : ∀ t, w * ∑ k ∈ Finset.range t, (1 - r) ^ k ≤ X t := by
  intro t
  induction t with
  | zero => simpa using hX0
  | succ t ih =>
    have e : ∑ k ∈ Finset.range t, (1 - r) ^ (k + 1) = (1 - r) * ∑ k ∈ Finset.range t, (1 - r) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have h1 : w * ∑ k ∈ Finset.range (t + 1), (1 - r) ^ k =
        (1 - r) * (w * ∑ k ∈ Finset.range t, (1 - r) ^ k) + w := by
      rw [Finset.sum_range_succ', pow_zero, e]
      ring
    rw [h1]
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ 1 - r)
    linarith [hstep t]

/-- **From an empty start (B1).** With `0 < r ≤ 1`, a stock that gets at least `w` a round and keeps at least the
share `1 − r` of itself is at least `w (1 − (1 − r)^t)/r` in round `t`, from a start that is not negative. -/
theorem stock_ge_closed (X : ℕ → ℝ) (r w : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hX0 : 0 ≤ X 0)
    (hstep : ∀ t, (1 - r) * X t + w ≤ X (t + 1)) (t : ℕ) : w * (1 - (1 - r) ^ t) / r ≤ X t := by
  have hb := stock_ge_geom X r w hr1 hX0 hstep t
  have hgeom : ∑ k ∈ Finset.range t, (1 - r) ^ k = (1 - (1 - r) ^ t) / r := by
    have hden : (1 - r) - 1 = -r := by ring
    rw [geom_sum_eq (by linarith : (1 - r) ≠ 1), hden, div_neg, ← neg_div]
    congr 1
    ring
  rw [hgeom, ← mul_div_assoc] at hb
  exact hb

/-- **An inflow beyond the recovery breaks every gate (B2).** Let `0 ≤ r ≤ 1` and `x* ≥ 0`. If a stock that is never
negative at the start gets at least `w` in every round and keeps at least the share `1 − r` of itself, and
`w > r x*`, then it exceeds `x*` in some round: whatever the gate admits, since admitted exposure only adds, and with
no recovery (`r = 0`) for every `w > 0`. -/
theorem outside_breaks (X : ℕ → ℝ) (r w xs : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hxs : 0 ≤ xs) (hX0 : 0 ≤ X 0)
    (hstep : ∀ t, (1 - r) * X t + w ≤ X (t + 1)) (hw : r * xs < w) : ∃ t, xs < X t := by
  have hw0 : 0 < w := lt_of_le_of_lt (mul_nonneg hr0 hxs) hw
  rcases eq_or_lt_of_le hr0 with h | h
  · subst h
    obtain ⟨n, hn⟩ := exists_nat_gt (xs / w)
    refine ⟨n, ?_⟩
    have hb := stock_ge_geom X 0 w (by norm_num) hX0 hstep n
    simp only [sub_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hb
    have : xs < w * n := by
      rw [div_lt_iff₀ hw0] at hn
      linarith
    linarith
  · have hq : 0 < 1 - r * xs / w := by
      rw [sub_pos, div_lt_one hw0]
      exact hw
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hq (by linarith : 1 - r < 1)
    refine ⟨n, ?_⟩
    have hb := stock_ge_closed X r w h hr1 hX0 hstep n
    have h1 : r * xs / w < 1 - (1 - r) ^ n := by linarith
    have h2 : r * xs < w * (1 - (1 - r) ^ n) := by
      rw [div_lt_iff₀ hw0] at h1
      linarith
    have h3 : xs < w * (1 - (1 - r) ^ n) / r := by
      rw [lt_div_iff₀ h]
      linarith
    linarith

/-! ## C. An inflow that grows with efficiency -/

/-- **A growing inflow takes the stock past its threshold for good (C1).** If the stock of round `t + 1` is at least
what routes outside add in round `t` (as it is when the stock, its recovered share and the admitted exposure are
never negative), and that inflow is at least `w₀ ρ^t` with `w₀ > 0` and `ρ > 1`, then for every `x*` there is a round
from which every round's stock exceeds `x*`, whatever the gate admits and however fast the stock recovers. -/
theorem growing_inflow_breaks (X w : ℕ → ℝ) (w₀ ρ xs : ℝ) (hw₀ : 0 < w₀) (hρ : 1 < ρ)
    (hgrow : ∀ t, w₀ * ρ ^ t ≤ w t) (hX : ∀ t, w t ≤ X (t + 1)) :
    ∃ t₀ : ℕ, ∀ t, t₀ ≤ t → xs < X t := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (xs / w₀) hρ
  refine ⟨n + 1, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hk : n ≤ k := by omega
  have h1 : ρ ^ n ≤ ρ ^ k := pow_le_pow_right₀ hρ.le hk
  have h2 : xs < w₀ * ρ ^ n := by
    rw [div_lt_iff₀ hw₀] at hn
    linarith
  have h3 : w₀ * ρ ^ n ≤ w₀ * ρ ^ k := mul_le_mul_of_nonneg_left h1 hw₀.le
  linarith [hgrow k, hX k]

/-- **The round at which the room runs out (C2).** With `w̄₀ > 0`, `r x* > 0` and `ρ > 1`, the inflow bound
`w̄₀ ρ^t` stays within the recovery `r x*`, so that A1 applies in round `t`, exactly when
`t ≤ log(r x*/w̄₀)/log ρ`. -/
theorem room_iff (wb₀ ρ rxs : ℝ) (t : ℕ) (hw : 0 < wb₀) (hK : 0 < rxs) (hρ : 1 < ρ) :
    wb₀ * ρ ^ t ≤ rxs ↔ (t : ℝ) ≤ Real.log (rxs / wb₀) / Real.log ρ := by
  have hb : 0 < Real.log ρ := Real.log_pos hρ
  have hq : 0 < rxs / wb₀ := div_pos hK hw
  have hp : 0 < ρ ^ t := pow_pos (by linarith) t
  rw [le_div_iff₀ hb, ← Real.log_pow, Real.log_le_log_iff hp hq, le_div_iff₀ hw, mul_comm]

/-! ## D. Worked -/

/-- **The worked stock with an inflow (D1).** With `x* = 1`, `ν̄ = 1/10` and `r = 1/20`, the constant request the gate
admits forever is `(r x* − w̄)/ν̄`: `1/2` with no inflow, `3/10` with an inflow bound of `1/50`, and `0` at `1/20`.
And `2^2 < 5 < 2^3`: an inflow bound of `1/100` that doubles every `D` rounds passes `r x* = 1/20` after between
`2D` and `3D` rounds. -/
theorem worked_inflow :
    ((1 : ℝ) / 20 * 1 - 0) / (1 / 10) = 1 / 2 ∧ ((1 : ℝ) / 20 * 1 - 1 / 50) / (1 / 10) = 3 / 10 ∧
      ((1 : ℝ) / 20 * 1 - 1 / 20) / (1 / 10) = 0 ∧ (1 / 20 : ℝ) / (1 / 100) = 5 ∧
      (2 : ℝ) ^ 2 < 5 ∧ (5 : ℝ) < 2 ^ 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end

end Veil.OutsideStock
