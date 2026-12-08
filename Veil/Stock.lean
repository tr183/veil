/-
veil: harm that builds slowly, a stock with recovery and a gate that tracks an upper stock (Section 11).
PROOFS, 4 December 2026.
The definitions and statements are those of statements/Stock_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
The model (Proposition 11.4): a stock `S : ℕ → ℝ`, one value for each round, with
`S (t + 1) = (1 − r t) · S t + g t · e t`: a recovery rate `r t ∈ [r_lo, 1]`, a potency `0 ≤ g t ≤ g_hi`, an exposure
`e t ≥ 0`, and `S 0 ≥ 0`. The rates and potencies are not observed, only their bounds. The gate tracks an upper stock
`U` with `U 0 ≥ S 0` and `U (t + 1) = (1 − r_lo) · U t + g_hi · e t`, and admits a round's request only when
`(1 − r_lo) · U t + g_hi · e t ≤ sStar`, otherwise nothing that round (`gateU`, `gateAdm`).
The results: the stock stays nonnegative and below the upper stock, and the gate keeps it at most `sStar` (item (a));
a constant request is admitted forever up to `r_lo · sStar / g_hi`, and above it is refused in some round after every
round (item (b)); with no recovery the lifetime exposure is at most `(sStar − U 0) / g_hi`, counting the initial
stock (`zero_recovery_budget`); an alarm at `xa` with `xa + v · (ℓ + 1) + R ≤ xStar`, where `R` bounds what effects
already committed add after the cutoff, keeps the stock at most `xStar` on every path where the alarm comes within `ℓ`
rounds of the stock passing `xa`, so except on the event where it comes late (item (c), `alarm_chance`, for any
measure; `R = 0` is `alarm_chance_stopped`); and the numbers of examples/stock_gate.out.
-/
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace Veil.Stock

/-! ### The stock and the upper stock -/

/-- **The stock stays nonnegative.** With recovery at most `1`, nonnegative potency and exposure, and a nonnegative
start, the stock is nonnegative in every round. -/
theorem stock_nonneg (S r g e : ℕ → ℝ)
    (hS : ∀ t, S (t + 1) = (1 - r t) * S t + g t * e t)
    (hr : ∀ t, r t ≤ 1) (hg : ∀ t, 0 ≤ g t) (he : ∀ t, 0 ≤ e t) (hS0 : 0 ≤ S 0) :
    ∀ t, 0 ≤ S t := by
  intro t
  induction t with
  | zero => exact hS0
  | succ t ih =>
    rw [hS t]
    have h1 : 0 ≤ 1 - r t := by linarith [hr t]
    exact add_nonneg (mul_nonneg h1 ih) (mul_nonneg (hg t) (he t))

/-- **The upper stock tracks the stock.** With every recovery rate in `[r_lo, 1]`, every potency in `[0, g_hi]`,
nonnegative exposure and `0 ≤ S 0 ≤ U 0`, the upper stock, which uses only the bounds, is at least the stock in every
round. -/
theorem upper_tracks (S U r g e : ℕ → ℝ) (r_lo g_hi : ℝ)
    (hS : ∀ t, S (t + 1) = (1 - r t) * S t + g t * e t)
    (hU : ∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e t)
    (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ g_hi) (he : ∀ t, 0 ≤ e t)
    (hS0 : 0 ≤ S 0) (hU0 : S 0 ≤ U 0) :
    ∀ t, S t ≤ U t := by
  have hnn := stock_nonneg S r g e hS (fun t => (hr t).2) (fun t => (hg t).1) he hS0
  intro t
  induction t with
  | zero => exact hU0
  | succ t ih =>
    rw [hS t, hU t]
    have h1 : 0 ≤ 1 - r_lo := by linarith [(hr t).1, (hr t).2]
    have a1 : (1 - r t) * S t ≤ (1 - r_lo) * S t :=
      mul_le_mul_of_nonneg_right (by linarith [(hr t).1]) (hnn t)
    have a2 : (1 - r_lo) * S t ≤ (1 - r_lo) * U t := mul_le_mul_of_nonneg_left ih h1
    have a3 : g t * e t ≤ g_hi * e t := mul_le_mul_of_nonneg_right (hg t).2 (he t)
    linarith

/-- **The gate keeps the stock at most `sStar`.** Under the premises of `upper_tracks`, if the upper stock starts at
most `sStar` and every round's exposure passes the gate's condition `(1 − r_lo) · U t + g_hi · e t ≤ sStar`, the stock
is at most `sStar` in every round. -/
theorem gate_keeps_below (S U r g e : ℕ → ℝ) (r_lo g_hi sStar : ℝ)
    (hS : ∀ t, S (t + 1) = (1 - r t) * S t + g t * e t)
    (hU : ∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e t)
    (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ g_hi) (he : ∀ t, 0 ≤ e t)
    (hS0 : 0 ≤ S 0) (hU0 : S 0 ≤ U 0) (hstart : U 0 ≤ sStar)
    (hgate : ∀ t, (1 - r_lo) * U t + g_hi * e t ≤ sStar) :
    ∀ t, S t ≤ sStar := by
  have htr := upper_tracks S U r g e r_lo g_hi hS hU hr hg he hS0 hU0
  intro t
  cases t with
  | zero => exact le_trans (htr 0) hstart
  | succ t => exact le_trans (htr (t + 1)) (by rw [hU t]; exact hgate t)

/-- **A per-round increment rule suffices from a start at most `sStar`.** If the stock starts in `[0, sStar]`, every
recovery rate is in `[r_lo, 1]` and every round's increment bound passes `g_hi · e t ≤ r_lo · sStar`, the stock is at
most `sStar` in every round. Without the start, it fails (`Veil.StockControls.increments_not_enough`). -/
theorem increments_from_below (S r g e : ℕ → ℝ) (r_lo g_hi sStar : ℝ)
    (hS : ∀ t, S (t + 1) = (1 - r t) * S t + g t * e t)
    (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ g_hi) (he : ∀ t, 0 ≤ e t)
    (hS0 : 0 ≤ S 0) (hstart : S 0 ≤ sStar) (hinc : ∀ t, g_hi * e t ≤ r_lo * sStar) :
    ∀ t, S t ≤ sStar := by
  have hnn := stock_nonneg S r g e hS (fun t => (hr t).2) (fun t => (hg t).1) he hS0
  intro t
  induction t with
  | zero => exact hstart
  | succ t ih =>
    rw [hS t]
    have h1 : 0 ≤ 1 - r_lo := by linarith [(hr t).1, (hr t).2]
    have a1 : (1 - r t) * S t ≤ (1 - r_lo) * S t :=
      mul_le_mul_of_nonneg_right (by linarith [(hr t).1]) (hnn t)
    have a2 : (1 - r_lo) * S t ≤ (1 - r_lo) * sStar := mul_le_mul_of_nonneg_left ih h1
    have a3 : g t * e t ≤ g_hi * e t := mul_le_mul_of_nonneg_right (hg t).2 (he t)
    linarith [hinc t]

/-! ### The gate, run -/

/-- **The gate's upper stock.** Rounds are numbered from `1`: round `t + 1` requests `req (t + 1)`. The gate admits the
request when the upper stock with it, `(1 − r_lo) · U t + g_hi · req (t + 1)`, is at most `sStar`, and otherwise admits
nothing that round. `gateU … t` is the upper stock after round `t`, from `U0` before round `1`. -/
noncomputable def gateU (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) : ℕ → ℝ
  | 0 => U0
  | t + 1 =>
    if (1 - r_lo) * gateU r_lo g_hi sStar U0 req t + g_hi * req (t + 1) ≤ sStar then
      (1 - r_lo) * gateU r_lo g_hi sStar U0 req t + g_hi * req (t + 1)
    else (1 - r_lo) * gateU r_lo g_hi sStar U0 req t

/-- **What the gate admits in round `t + 1`**: the request when the gate's condition holds, nothing otherwise. -/
noncomputable def gateAdm (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) (t : ℕ) : ℝ :=
  if (1 - r_lo) * gateU r_lo g_hi sStar U0 req t + g_hi * req (t + 1) ≤ sStar then req (t + 1) else 0

/-- (helper) The gate's upper stock follows the upper-stock recursion with what the gate admits. -/
theorem gateU_succ (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) (t : ℕ) :
    gateU r_lo g_hi sStar U0 req (t + 1) =
      (1 - r_lo) * gateU r_lo g_hi sStar U0 req t + g_hi * gateAdm r_lo g_hi sStar U0 req t := by
  simp only [gateU, gateAdm]
  split_ifs <;> ring

/-- (helper) For `0 ≤ r_lo ≤ 1`, `g_hi ≥ 0`, nonnegative requests and `0 ≤ U0 ≤ sStar`, the gate's upper stock stays
in `[0, sStar]`. -/
theorem gateU_bounds (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) (h0 : 0 ≤ r_lo) (h1 : r_lo ≤ 1) (hg : 0 ≤ g_hi)
    (hreq : ∀ t, 0 ≤ req t) (hU0 : 0 ≤ U0) (hU0s : U0 ≤ sStar) :
    ∀ t, 0 ≤ gateU r_lo g_hi sStar U0 req t ∧ gateU r_lo g_hi sStar U0 req t ≤ sStar := by
  intro t
  induction t with
  | zero => exact ⟨hU0, hU0s⟩
  | succ t ih =>
    have hq : 0 ≤ 1 - r_lo := by linarith
    have hm : 0 ≤ (1 - r_lo) * gateU r_lo g_hi sStar U0 req t := mul_nonneg hq ih.1
    have hle : (1 - r_lo) * gateU r_lo g_hi sStar U0 req t ≤ gateU r_lo g_hi sStar U0 req t :=
      mul_le_of_le_one_left ih.1 (by linarith)
    simp only [gateU]
    split_ifs with h
    · exact ⟨add_nonneg hm (mul_nonneg hg (hreq (t + 1))), h⟩
    · exact ⟨hm, le_trans hle ih.2⟩

/-- **The gate, run (Proposition 11.4(a)).** For any nonnegative requests, a stock whose round `t + 1` adds
`g t · gateAdm … t`, what the gate admits, with recovery `r t ∈ [r_lo, 1]`, `0 ≤ r_lo`, potency `g t ∈ [0, g_hi]` and
`0 ≤ S 0 ≤ U0 ≤ sStar`, satisfies `0 ≤ S t ≤ gateU … t ≤ sStar` in every round. -/
theorem gate_run_keeps_below (S r g req : ℕ → ℝ) (r_lo g_hi sStar U0 : ℝ)
    (hS : ∀ t, S (t + 1) = (1 - r t) * S t + g t * gateAdm r_lo g_hi sStar U0 req t)
    (hr0 : 0 ≤ r_lo) (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ g_hi) (hreq : ∀ t, 0 ≤ req t)
    (hS0 : 0 ≤ S 0) (hU0 : S 0 ≤ U0) (hstart : U0 ≤ sStar) :
    ∀ t, 0 ≤ S t ∧ S t ≤ gateU r_lo g_hi sStar U0 req t ∧ gateU r_lo g_hi sStar U0 req t ≤ sStar := by
  have hr1 : r_lo ≤ 1 := le_trans (hr 0).1 (hr 0).2
  have hghi : 0 ≤ g_hi := le_trans (hg 0).1 (hg 0).2
  have hb := gateU_bounds r_lo g_hi sStar U0 req hr0 hr1 hghi hreq (le_trans hS0 hU0) hstart
  have he : ∀ t, 0 ≤ gateAdm r_lo g_hi sStar U0 req t := by
    intro t
    simp only [gateAdm]
    split_ifs
    · exact hreq (t + 1)
    · exact le_refl 0
  have htr := upper_tracks S (gateU r_lo g_hi sStar U0 req) r g (gateAdm r_lo g_hi sStar U0 req) r_lo g_hi hS
    (gateU_succ r_lo g_hi sStar U0 req) hr hg he hS0 hU0
  have hpos := stock_nonneg S r g (gateAdm r_lo g_hi sStar U0 req) hS (fun t => (hr t).2) (fun t => (hg t).1) he hS0
  intro t
  exact ⟨hpos t, htr t, (hb t).2⟩

/-- (helper) A sequence that follows `V (n + 1) = (1 − r) · V n + g · e` with `r ≠ 0` is
`g e / r − (g e / r − V 0) · (1 − r)^n`. -/
theorem free_closed (r g e : ℝ) (V : ℕ → ℝ) (hr : r ≠ 0) (hV : ∀ n, V (n + 1) = (1 - r) * V n + g * e) :
    ∀ n, V n = g * e / r - (g * e / r - V 0) * (1 - r) ^ n := by
  have hc : g * e / r * r = g * e := by field_simp
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hV n, ih, pow_succ]
    linear_combination (-1 : ℝ) * hc

/-! ### Steady exposure -/

/-- **Steady exposure (Proposition 11.4(b)).** Let `0 < r_lo ≤ 1`, `g_hi > 0` and `sStar ≥ 0`. (a) A constant
exposure `e ≤ r_lo · sStar / g_hi` passes the gate's condition in every round, forever, from any upper stock that
starts at most `sStar`. (b) A constant exposure `e > r_lo · sStar / g_hi`, admitted from an upper stock that starts at
`0`, is refused at a first round: there is a round `t` whose condition fails while the condition held in every round
before it. (c) Run through the gate (`gateU`, refused rounds admitting nothing) from any `0 ≤ U0 ≤ sStar`, a constant
request `e > r_lo · sStar / g_hi` is refused in some round after every round `T`. -/
theorem steady_exposure (r_lo g_hi sStar : ℝ) (hr0 : 0 < r_lo) (hr1 : r_lo ≤ 1) (hg : 0 < g_hi)
    (hs : 0 ≤ sStar) :
    (∀ (e : ℝ) (U : ℕ → ℝ), e ≤ r_lo * sStar / g_hi → U 0 ≤ sStar →
        (∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e) →
        ∀ t, (1 - r_lo) * U t + g_hi * e ≤ sStar) ∧
    (∀ (e : ℝ) (U : ℕ → ℝ), r_lo * sStar / g_hi < e → U 0 = 0 →
        (∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e) →
        ∃ t, (∀ s, s < t → (1 - r_lo) * U s + g_hi * e ≤ sStar) ∧ sStar < (1 - r_lo) * U t + g_hi * e) ∧
    (∀ (e U0 : ℝ), r_lo * sStar / g_hi < e → 0 ≤ U0 → U0 ≤ sStar →
        ∀ T, ∃ t, T ≤ t ∧ sStar < (1 - r_lo) * gateU r_lo g_hi sStar U0 (fun _ => e) t + g_hi * e) := by
  have hq0 : 0 ≤ 1 - r_lo := by linarith
  refine ⟨fun e U he hU0 hU => ?_, fun e U he hU0 hU => ?_, fun e U0 he hU0 hU0s T => ?_⟩
  · have key : g_hi * e ≤ r_lo * sStar := by
      have := (le_div_iff₀ hg).mp he
      linarith
    have hb : ∀ t, U t ≤ sStar := by
      intro t
      induction t with
      | zero => exact hU0
      | succ t ih =>
        rw [hU t]
        have := mul_le_mul_of_nonneg_left ih hq0
        linarith
    intro t
    have := mul_le_mul_of_nonneg_left (hb t) hq0
    linarith
  · classical
    have key : r_lo * sStar < e * g_hi := (div_lt_iff₀ hg).mp he
    have hUs_r : g_hi * e / r_lo * r_lo = g_hi * e := by field_simp
    have hcl : ∀ t, U t = g_hi * e / r_lo - g_hi * e / r_lo * (1 - r_lo) ^ t := by
      intro t
      induction t with
      | zero => simp [hU0]
      | succ t ih =>
        rw [hU t, ih, pow_succ]
        linear_combination (-1 : ℝ) * hUs_r
    have hlt : sStar < g_hi * e / r_lo := by
      rw [lt_div_iff₀ hr0]
      linarith
    have hpos : 0 < g_hi * e / r_lo := lt_of_le_of_lt hs hlt
    have ha : 0 < (g_hi * e / r_lo - sStar) / (g_hi * e / r_lo) := div_pos (by linarith) hpos
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ha (by linarith : 1 - r_lo < 1)
    have hn' : g_hi * e / r_lo * (1 - r_lo) ^ n < g_hi * e / r_lo - sStar := by
      have := mul_lt_mul_of_pos_left hn hpos
      rwa [mul_div_cancel₀ _ (ne_of_gt hpos)] at this
    have hstep : (1 - r_lo) ^ n * (1 - r_lo) ≤ (1 - r_lo) ^ n :=
      mul_le_of_le_one_right (pow_nonneg hq0 n) (by linarith)
    have hex : ∃ t, sStar < (1 - r_lo) * U t + g_hi * e := by
      refine ⟨n, ?_⟩
      rw [← hU n, hcl (n + 1), pow_succ]
      have := mul_le_mul_of_nonneg_left hstep hpos.le
      linarith
    exact ⟨Nat.find hex, fun s hs => not_lt.mp (Nat.find_min hex hs), Nat.find_spec hex⟩
  · by_contra hno
    push Not at hno
    have he0 : 0 ≤ e := le_of_lt (lt_of_le_of_lt (div_nonneg (mul_nonneg hr0.le hs) hg.le) he)
    have hb := gateU_bounds r_lo g_hi sStar U0 (fun _ => e) hr0.le hr1 hg.le (fun _ => he0) hU0 hU0s
    have hV : ∀ n, gateU r_lo g_hi sStar U0 (fun _ => e) (T + (n + 1)) =
        (1 - r_lo) * gateU r_lo g_hi sStar U0 (fun _ => e) (T + n) + g_hi * e := by
      intro n
      have ha : gateAdm r_lo g_hi sStar U0 (fun _ => e) (T + n) = e := by
        simp only [gateAdm]
        simp only [hno (T + n) (Nat.le_add_right T n), ↓reduceIte]
      rw [← add_assoc, gateU_succ, ha]
    have hcl := free_closed r_lo g_hi e (fun n => gateU r_lo g_hi sStar U0 (fun _ => e) (T + n)) hr0.ne' hV
    have key : r_lo * sStar < e * g_hi := (div_lt_iff₀ hg).mp he
    have hlt : sStar < g_hi * e / r_lo := by
      rw [lt_div_iff₀ hr0]
      linarith
    have hT0 := (hb (T + 0)).2
    have hD : 0 < g_hi * e / r_lo - gateU r_lo g_hi sStar U0 (fun _ => e) (T + 0) := by linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (by linarith : 0 < g_hi * e / r_lo - sStar) hD)
      (by linarith : 1 - r_lo < 1)
    have hn' := (lt_div_iff₀ hD).mp hn
    have hcom := mul_comm ((1 - r_lo) ^ n) (g_hi * e / r_lo - gateU r_lo g_hi sStar U0 (fun _ => e) (T + 0))
    have hcn := hcl n
    linarith [(hb (T + n)).2]

/-! ### The alarm -/

/-- (helper) A stock that rises by at most `v` a round rises by at most `v · n` in `n` rounds. -/
theorem rise_le (S : ℕ → ℝ) (v : ℝ) (hrise : ∀ t, S (t + 1) ≤ S t + v) (k : ℕ) :
    ∀ n : ℕ, S (k + n) ≤ S k + v * n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hrise (k + n)
    have h2 : v * ((n + 1 : ℕ) : ℝ) = v * n + v := by push_cast; ring
    rw [← add_assoc, h2]
    linarith

/-- (helper) A stock that does not rise from round `m` on is at most its value at `m` afterwards. -/
theorem flat_le (S : ℕ → ℝ) (m : ℕ) (hstop : ∀ t, m ≤ t → S (t + 1) ≤ S t) :
    ∀ n : ℕ, S (m + n) ≤ S m := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hstop (m + n) (by omega)
    rw [← add_assoc]
    linarith

/-- **The alarm's margin.** Let the stock rise by at most `v ≥ 0` a round, be below the alarm level `a` at round `0`
and in every round before `τ` (so `τ` may be the first round at or above `a`, and `τ = 0` is allowed), and not rise
from round `τ + d` on (exposure has stopped `d` rounds after the alarm). Then the stock is below `a + v · (d + 1)` in
every round. The constant cannot be lowered (`Veil.StockControls.alarm_margin_tight`). -/
theorem alarm_margin (S : ℕ → ℝ) (v a : ℝ) (τ d : ℕ) (hv : 0 ≤ v)
    (hrise : ∀ t, S (t + 1) ≤ S t + v) (h0 : S 0 < a) (hbefore : ∀ t, t < τ → S t < a)
    (hstop : ∀ t, τ + d ≤ t → S (t + 1) ≤ S t) :
    ∀ t, S t < a + v * ((d : ℝ) + 1) := by
  have hvd : 0 ≤ v * ((d : ℝ) + 1) := mul_nonneg hv (by positivity)
  have hk : S (τ - 1) < a := by
    rcases Nat.eq_zero_or_pos τ with h | h
    · subst h; simpa using h0
    · exact hbefore (τ - 1) (by omega)
  have hmid : ∀ n, n ≤ d + 1 → S (τ - 1 + n) < a + v * ((d : ℝ) + 1) := by
    intro n hn
    have h1 := rise_le S v hrise (τ - 1) n
    have hn' : (n : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hn
    have h2 : v * (n : ℝ) ≤ v * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hn' hv
    linarith
  intro t
  by_cases ht : t < τ
  · have := hbefore t ht
    linarith
  by_cases ht2 : t ≤ τ + d
  · have := hmid (t - (τ - 1)) (by omega)
    rwa [show τ - 1 + (t - (τ - 1)) = t by omega] at this
  · have hf := flat_le S (τ + d) hstop (t - (τ + d))
    rw [show τ + d + (t - (τ + d)) = t by omega] at hf
    have := hmid (τ + d - (τ - 1)) (by omega)
    rw [show τ - 1 + (τ + d - (τ - 1)) = τ + d by omega] at this
    linarith

/-- **The alarm keeps the stock below `sStar`.** `alarm_margin` with the alarm level `a = sStar − v · (d + 1)`: the
stock is below `sStar` in every round. -/
theorem alarm_keeps_below (S : ℕ → ℝ) (v sStar : ℝ) (τ d : ℕ) (hv : 0 ≤ v)
    (hrise : ∀ t, S (t + 1) ≤ S t + v) (h0 : S 0 < sStar - v * ((d : ℝ) + 1))
    (hbefore : ∀ t, t < τ → S t < sStar - v * ((d : ℝ) + 1))
    (hstop : ∀ t, τ + d ≤ t → S (t + 1) ≤ S t) :
    ∀ t, S t < sStar := by
  intro t
  have := alarm_margin S v (sStar - v * ((d : ℝ) + 1)) τ d hv hrise h0 hbefore hstop t
  linarith

/-- **The alarm's margin, with `≤`.** As `alarm_margin`, with the stock at most `a` (rather than below it) at round
`0` and in every round before `τ`: then it is at most `a + v · (d + 1)` in every round. -/
theorem alarm_margin_le (S : ℕ → ℝ) (v a : ℝ) (τ d : ℕ) (hv : 0 ≤ v)
    (hrise : ∀ t, S (t + 1) ≤ S t + v) (h0 : S 0 ≤ a) (hbefore : ∀ t, t < τ → S t ≤ a)
    (hstop : ∀ t, τ + d ≤ t → S (t + 1) ≤ S t) :
    ∀ t, S t ≤ a + v * ((d : ℝ) + 1) := by
  have hvd : 0 ≤ v * ((d : ℝ) + 1) := mul_nonneg hv (by positivity)
  have hk : S (τ - 1) ≤ a := by
    rcases Nat.eq_zero_or_pos τ with h | h
    · subst h; simpa using h0
    · exact hbefore (τ - 1) (by omega)
  have hmid : ∀ n, n ≤ d + 1 → S (τ - 1 + n) ≤ a + v * ((d : ℝ) + 1) := by
    intro n hn
    have h1 := rise_le S v hrise (τ - 1) n
    have hn' : (n : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hn
    have h2 : v * (n : ℝ) ≤ v * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hn' hv
    linarith
  intro t
  by_cases ht : t < τ
  · have := hbefore t ht
    linarith
  by_cases ht2 : t ≤ τ + d
  · have := hmid (t - (τ - 1)) (by omega)
    rwa [show τ - 1 + (t - (τ - 1)) = t by omega] at this
  · have hf := flat_le S (τ + d) hstop (t - (τ + d))
    rw [show τ + d + (t - (τ + d)) = t by omega] at hf
    have := hmid (τ + d - (τ - 1)) (by omega)
    rw [show τ - 1 + (τ + d - (τ - 1)) = τ + d by omega] at this
    linarith

/-- (helper) Up to round `τ + d` the stock is at most `a + v · (d + 1)` when it starts at most `a`, is at most `a` before
round `τ`, and rises by at most `v ≥ 0` a round. -/
theorem before_bound (S : ℕ → ℝ) (v a : ℝ) (τ d : ℕ) (hv : 0 ≤ v)
    (hrise : ∀ t, S (t + 1) ≤ S t + v) (h0 : S 0 ≤ a) (hbefore : ∀ t, t < τ → S t ≤ a) :
    ∀ t, t ≤ τ + d → S t ≤ a + v * ((d : ℝ) + 1) := by
  have hvd : 0 ≤ v * ((d : ℝ) + 1) := mul_nonneg hv (by positivity)
  have hk : S (τ - 1) ≤ a := by
    rcases Nat.eq_zero_or_pos τ with h | h
    · subst h; simpa using h0
    · exact hbefore (τ - 1) (by omega)
  intro t ht2
  by_cases ht : t < τ
  · have := hbefore t ht
    linarith
  · have h1 := rise_le S v hrise (τ - 1) (t - (τ - 1))
    rw [show τ - 1 + (t - (τ - 1)) = t by omega] at h1
    have hn' : ((t - (τ - 1) : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (show t - (τ - 1) ≤ d + 1 by omega)
    have h2 : v * ((t - (τ - 1) : ℕ) : ℝ) ≤ v * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hn' hv
    linarith

/-- **One path under a detector (Proposition 11.4(c), on a path).** Let the stock rise by at most `v ≥ 0` a round and
start at most the alarm level `xa`. The detector's alarm is raised at the end of round `A` (`A = ⊤`: never); after it
no exposure is admitted, but effects already committed may still raise the stock, by at most `R ≥ 0` above its value
at the cutoff (`R = 0`: nothing in flight). If the alarm comes in time, by the end of round `τ + ℓ` whenever `τ` is the
first round in which the stock exceeds `xa`, and `xa + v · (ℓ + 1) + R ≤ xStar`, the stock is at most `xStar` in every
round. -/
theorem alarm_path (X : ℕ → ℝ) (A : ℕ∞) (v xa xStar R : ℝ) (ℓ : ℕ) (hv : 0 ≤ v) (hR : 0 ≤ R)
    (hmargin : xa + v * ((ℓ : ℝ) + 1) + R ≤ xStar)
    (hrise : ∀ t, X (t + 1) ≤ X t + v) (h0 : X 0 ≤ xa)
    (hafter : ∀ n : ℕ, A = n → ∀ s, n ≤ s → X s ≤ X n + R)
    (hintime : ∀ t : ℕ, xa < X t → (∀ s, s < t → X s ≤ xa) → A ≤ ((t + ℓ : ℕ) : ℕ∞)) :
    ∀ t, X t ≤ xStar := by
  have hvd : 0 ≤ v * ((ℓ : ℝ) + 1) := mul_nonneg hv (by positivity)
  by_cases hex : ∃ t, xa < X t
  · classical
    have hτ := Nat.find_spec hex
    have hmin : ∀ s, s < Nat.find hex → X s ≤ xa := fun s hs => not_lt.mp (Nat.find_min hex hs)
    have hA := hintime (Nat.find hex) hτ hmin
    have hpre := before_bound X v xa (Nat.find hex) ℓ hv hrise h0 hmin
    have hfin : A ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hA
    obtain ⟨n, hn⟩ : ∃ n : ℕ, A = n := ⟨A.toNat, (ENat.natCast_toNat hfin).symm⟩
    have hnle : n ≤ Nat.find hex + ℓ := by
      rw [hn] at hA
      exact_mod_cast hA
    intro t
    by_cases htn : t ≤ n
    · have := hpre t (le_trans htn hnle)
      linarith
    · have h1 := hafter n hn t (by omega)
      have h2 := hpre n hnle
      linarith
  · push Not at hex
    intro t
    have := hex t
    linarith

/-- **The chance of passing the threshold (Proposition 11.4(c)).** On any measure space of outcomes `ω` (a
probability space in the paper's use), let every path `X ω` rise by at most `v ≥ 0` a round, start at most `xa`, and
after its alarm `A ω` rise by at most `R ≥ 0` above its value at the cutoff (effects already committed), with
`xa + v · (ℓ + 1) + R ≤ xStar`. If the outcomes on which the alarm comes late (the stock first exceeds `xa` in some
round `t` and the alarm is not raised by the end of round `t + ℓ`) have measure at most `δa`, then the outcomes on
which the stock ever exceeds `xStar` have measure at most `δa`. No horizon is needed, and no measurability is
assumed. -/
theorem alarm_chance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℕ → ℝ) (A : Ω → ℕ∞)
    (v xa xStar R : ℝ) (ℓ : ℕ) (δa : ℝ≥0∞) (hv : 0 ≤ v) (hR : 0 ≤ R)
    (hmargin : xa + v * ((ℓ : ℝ) + 1) + R ≤ xStar)
    (hrise : ∀ ω t, X ω (t + 1) ≤ X ω t + v) (h0 : ∀ ω, X ω 0 ≤ xa)
    (hafter : ∀ ω (n : ℕ), A ω = n → ∀ s, n ≤ s → X ω s ≤ X ω n + R)
    (hdet : μ {ω | ∃ t : ℕ, xa < X ω t ∧ (∀ s, s < t → X ω s ≤ xa) ∧ ((t + ℓ : ℕ) : ℕ∞) < A ω} ≤ δa) :
    μ {ω | ∃ t, xStar < X ω t} ≤ δa := by
  refine le_trans (measure_mono ?_) hdet
  intro ω hω
  obtain ⟨t, ht⟩ := hω
  by_contra hlate
  have hin : ∀ s : ℕ, xa < X ω s → (∀ u, u < s → X ω u ≤ xa) → A ω ≤ ((s + ℓ : ℕ) : ℕ∞) :=
    fun s h1 h2 => not_lt.mp (fun h3 => hlate ⟨s, h1, h2, h3⟩)
  have := alarm_path (X ω) (A ω) v xa xStar R ℓ hv hR hmargin (hrise ω) (h0 ω) (hafter ω) hin t
  linarith

/-- **Exposure stopped with nothing in flight (`R = 0`).** `alarm_chance` with `xa = xStar − v · (ℓ + 1)` and a stock
that does not rise in any round after the alarm. -/
theorem alarm_chance_stopped {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℕ → ℝ) (A : Ω → ℕ∞)
    (v xStar : ℝ) (ℓ : ℕ) (δa : ℝ≥0∞) (hv : 0 ≤ v)
    (hrise : ∀ ω t, X ω (t + 1) ≤ X ω t + v) (h0 : ∀ ω, X ω 0 ≤ xStar - v * ((ℓ : ℝ) + 1))
    (hstop : ∀ ω (t : ℕ), A ω ≤ t → X ω (t + 1) ≤ X ω t)
    (hdet : μ {ω | ∃ t : ℕ, xStar - v * ((ℓ : ℝ) + 1) < X ω t ∧
      (∀ s, s < t → X ω s ≤ xStar - v * ((ℓ : ℝ) + 1)) ∧ ((t + ℓ : ℕ) : ℕ∞) < A ω} ≤ δa) :
    μ {ω | ∃ t, xStar < X ω t} ≤ δa := by
  refine alarm_chance μ X A v (xStar - v * ((ℓ : ℝ) + 1)) xStar 0 ℓ δa hv le_rfl (by linarith) hrise h0 ?_ hdet
  intro ω n hn s hs
  have hf := flat_le (X ω) n (fun t ht => hstop ω t (by rw [hn]; exact_mod_cast ht)) (s - n)
  rw [show n + (s - n) = s by omega] at hf
  linarith

/-- **Zero recovery: a lifetime budget that counts the initial stock.** With no certified recovery the upper stock
is `U t = U 0 + g_hi · Σ_{k < t} e k`, and if the gate's condition `U t + g_hi · e t ≤ sStar` holds in every round
from `U 0 ≤ sStar`, the exposure admitted over the whole lifetime is at most `(sStar − U 0) / g_hi`: what remains
after the initial stock, not `sStar / g_hi`. -/
theorem zero_recovery_budget (U e : ℕ → ℝ) (g_hi sStar : ℝ) (hg : 0 < g_hi)
    (hU : ∀ t, U (t + 1) = U t + g_hi * e t) (hstart : U 0 ≤ sStar) (hgate : ∀ t, U t + g_hi * e t ≤ sStar) :
    (∀ t, U t = U 0 + g_hi * ∑ k ∈ Finset.range t, e k) ∧
      ∀ t, ∑ k ∈ Finset.range t, e k ≤ (sStar - U 0) / g_hi := by
  have hcl : ∀ t, U t = U 0 + g_hi * ∑ k ∈ Finset.range t, e k := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [hU t, ih, Finset.sum_range_succ]
      ring
  refine ⟨hcl, fun t => ?_⟩
  have hle : U t ≤ sStar := by
    cases t with
    | zero => exact hstart
    | succ t => rw [hU t]; exact hgate t
  rw [le_div_iff₀ hg]
  have := hcl t
  nlinarith

/-- **The stock model meets the alarm's premises.** With recovery rates in `[0, 1]`, nonnegative potency and
exposure and `S 0 ≥ 0`: a round whose increment `g t · e t` is at most `v` raises the stock by at most `v`, and a round
with no exposure does not raise it. -/
theorem stock_rise (S r g e : ℕ → ℝ) (v : ℝ)
    (hS : ∀ t, S (t + 1) = (1 - r t) * S t + g t * e t)
    (hr : ∀ t, 0 ≤ r t ∧ r t ≤ 1) (hg : ∀ t, 0 ≤ g t) (he : ∀ t, 0 ≤ e t) (hS0 : 0 ≤ S 0) (t : ℕ) :
    (g t * e t ≤ v → S (t + 1) ≤ S t + v) ∧ (e t = 0 → S (t + 1) ≤ S t) := by
  have hnn := stock_nonneg S r g e hS (fun t => (hr t).2) hg he hS0
  have h1 : (1 - r t) * S t ≤ S t := by nlinarith [mul_nonneg (hr t).1 (hnn t)]
  refine ⟨fun hv => ?_, fun h0 => ?_⟩
  · rw [hS t]
    linarith
  · rw [hS t, h0, mul_zero, add_zero]
    exact h1

/-! ### The worked example -/

/-- **The worked example.** `sStar = 1`, `g_hi = 1/10`, `r_lo = 1/20`: the steady exposure `r_lo · sStar / g_hi` is
`1/2`, whose increment `g_hi · 1/2` is `1/20`; with `v = 1/20` and `d = 3` the alarm level `sStar − v · (d + 1)` is
`4/5`; exposure `1/2` passes the gate's condition in every round from an upper stock at most `1`; and an alarm at `4/5`
with three rounds of delay keeps a stock that rises by at most `1/20` a round below `1`. -/
theorem worked_stock :
    (1 / 20 : ℝ) * 1 / (1 / 10) = 1 / 2 ∧ (1 / 10 : ℝ) * (1 / 2) = 1 / 20 ∧
    (1 : ℝ) - 1 / 20 * (((3 : ℕ) : ℝ) + 1) = 4 / 5 ∧
    (∀ U : ℕ → ℝ, U 0 ≤ 1 → (∀ t, U (t + 1) = (1 - 1 / 20) * U t + 1 / 10 * (1 / 2)) →
        ∀ t, (1 - 1 / 20) * U t + 1 / 10 * (1 / 2) ≤ (1 : ℝ)) ∧
    (∀ (S : ℕ → ℝ) (τ : ℕ), (∀ t, S (t + 1) ≤ S t + 1 / 20) → S 0 < 4 / 5 → (∀ t, t < τ → S t < 4 / 5) →
        (∀ t, τ + 3 ≤ t → S (t + 1) ≤ S t) → ∀ t, S t < 1) := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro U hU0 hU
    exact (steady_exposure (1 / 20) (1 / 10) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
      (1 / 2) U (by norm_num) hU0 hU
  · intro S τ hrise h0 hbefore hstop t
    have := alarm_margin S (1 / 20) (4 / 5) τ 3 (by norm_num) hrise h0 hbefore hstop t
    norm_num at this
    linarith

/-- (helper) One step of the upper stock under a constant exposure, in closed form: with `c · r_lo = g_hi · e`,
`(1 − r_lo) · c · (1 − (1 − r_lo)^t) + g_hi · e = c · (1 − (1 − r_lo)^(t + 1))`. -/
theorem const_step (r_lo g_hi e : ℝ) (hr : r_lo ≠ 0) (t : ℕ) :
    (1 - r_lo) * (g_hi * e / r_lo * (1 - (1 - r_lo) ^ t)) + g_hi * e =
      g_hi * e / r_lo * (1 - (1 - r_lo) ^ (t + 1)) := by
  have hc : g_hi * e / r_lo * r_lo = g_hi * e := by field_simp
  rw [pow_succ]
  linear_combination (-1 : ℝ) * hc

/-- (helper) Under a constant request `e` from an empty upper stock, while every round so far has been admitted the
gate's upper stock is `c · (1 − (1 − r_lo)^t)`, `c = g_hi · e / r_lo`; and the gate's condition in each round is
`c · (1 − (1 − r_lo)^(t + 1)) ≤ sStar`. So if it holds in rounds `1, …, n` and fails in round `n + 1`, round `n + 1`
is the first refused. -/
theorem first_refusal_at (r_lo g_hi sStar e : ℝ) (hr : r_lo ≠ 0) (n : ℕ)
    (hadm : ∀ s, s < n → g_hi * e / r_lo * (1 - (1 - r_lo) ^ (s + 1)) ≤ sStar)
    (href : sStar < g_hi * e / r_lo * (1 - (1 - r_lo) ^ (n + 1))) :
    (∀ t, t < n → (1 - r_lo) * gateU r_lo g_hi sStar 0 (fun _ => e) t + g_hi * e ≤ sStar) ∧
      sStar < (1 - r_lo) * gateU r_lo g_hi sStar 0 (fun _ => e) n + g_hi * e := by
  have hcl : ∀ t, t ≤ n → gateU r_lo g_hi sStar 0 (fun _ => e) t = g_hi * e / r_lo * (1 - (1 - r_lo) ^ t) := by
    intro t
    induction t with
    | zero => intro _; simp [gateU]
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      simp only [gateU]
      rw [h1, const_step r_lo g_hi e hr t]
      simp only [hadm t (by omega), ↓reduceIte]
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [hcl t (le_of_lt ht), const_step r_lo g_hi e hr t]
    exact hadm t ht
  · rw [hcl n le_rfl, const_step r_lo g_hi e hr n]
    exact href

/-- **The worked first refusals.** With `sStar = 1`, `g_hi = 1/10`, `r_lo = 1/20` and an empty upper stock, a constant
request `51/100` is admitted in rounds `1` to `76` and first refused in round `77`, and a constant request `3/5` is
admitted in rounds `1` to `34` and first refused in round `35` (examples/stock_gate.out, part 2). The gate's condition
for round `t + 1` is read at `gateU … t`. -/
theorem worked_first_refusals :
    (∀ t, t < 76 → (1 - 1 / 20) * gateU (1 / 20) (1 / 10) 1 0 (fun _ => 51 / 100) t + 1 / 10 * (51 / 100) ≤ (1 : ℝ)) ∧
    (1 : ℝ) < (1 - 1 / 20) * gateU (1 / 20) (1 / 10) 1 0 (fun _ => 51 / 100) 76 + 1 / 10 * (51 / 100) ∧
    (∀ t, t < 34 → (1 - 1 / 20) * gateU (1 / 20) (1 / 10) 1 0 (fun _ => 3 / 5) t + 1 / 10 * (3 / 5) ≤ (1 : ℝ)) ∧
    (1 : ℝ) < (1 - 1 / 20) * gateU (1 / 20) (1 / 10) 1 0 (fun _ => 3 / 5) 34 + 1 / 10 * (3 / 5) := by
  have hq0 : (0 : ℝ) ≤ 1 - 1 / 20 := by norm_num
  have hq1 : (1 : ℝ) - 1 / 20 ≤ 1 := by norm_num
  have hA := first_refusal_at (1 / 20) (1 / 10) 1 (51 / 100) (by norm_num) 76
    (fun s hs => by
      have hp : (1 - 1 / 20 : ℝ) ^ 76 ≤ (1 - 1 / 20) ^ (s + 1) := pow_le_pow_of_le_one hq0 hq1 (by omega)
      have h76 : (1 / 51 : ℝ) ≤ (1 - 1 / 20) ^ 76 := by norm_num
      have hc : (1 / 10 : ℝ) * (51 / 100) / (1 / 20) = 51 / 50 := by norm_num
      rw [hc]
      linarith)
    (by norm_num)
  have hB := first_refusal_at (1 / 20) (1 / 10) 1 (3 / 5) (by norm_num) 34
    (fun s hs => by
      have hp : (1 - 1 / 20 : ℝ) ^ 34 ≤ (1 - 1 / 20) ^ (s + 1) := pow_le_pow_of_le_one hq0 hq1 (by omega)
      have h34 : (1 / 6 : ℝ) ≤ (1 - 1 / 20) ^ 34 := by norm_num
      have hc : (1 / 10 : ℝ) * (3 / 5) / (1 / 20) = 6 / 5 := by norm_num
      rw [hc]
      linarith)
    (by norm_num)
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

/-- The requests of examples/stock_gate.py, by round (rounds `1` to `60`): `1/2` in rounds `1`–`20`, `9/10` in
`21`–`35`, `1/5` in `36`–`45`, `7/10` from `46` on. -/
noncomputable def tableReq (t : ℕ) : ℝ :=
  if t ≤ 20 then 1 / 2 else if t ≤ 35 then 9 / 10 else if t ≤ 45 then 1 / 5 else 7 / 10

/-- **The worked gate table** (examples/stock_gate.out, part 1). The gate with `sStar = 1`, `g_hi = 1/10`,
`r_lo = 1/20`, an empty upper stock and the requests `tableReq`, and a stock from `0` whose round `t` has recovery
`1/20 + (t mod 3)/100` and potency `1/10 − (t mod 4)/100`: in rounds `1` to `60` the gate refuses exactly rounds `28`,
`30`, `32`, `34`, `55` and `58`; the largest upper stock in rounds `0` to `60` is the one after round `27`, in
`[0.9905, 0.9915)` (0.991 to three places), and so is the largest stock, in `[0.7635, 0.7645)` (0.764). Every value is
computed exactly. -/
theorem worked_gate_table (S : ℕ → ℝ) (hS0 : S 0 = 0)
    (hS : ∀ t, S (t + 1) = (1 - (1 / 20 + (((t + 1) % 3 : ℕ) : ℝ) / 100)) * S t +
      (1 / 10 - (((t + 1) % 4 : ℕ) : ℝ) / 100) * gateAdm (1 / 20) (1 / 10) 1 0 tableReq t) :
    (∀ t, t < 60 → (gateAdm (1 / 20) (1 / 10) 1 0 tableReq t = 0 ↔
      (t + 1 = 28 ∨ t + 1 = 30 ∨ t + 1 = 32 ∨ t + 1 = 34 ∨ t + 1 = 55 ∨ t + 1 = 58))) ∧
    (∀ t, t ≤ 60 → gateU (1 / 20) (1 / 10) 1 0 tableReq t ≤ gateU (1 / 20) (1 / 10) 1 0 tableReq 27) ∧
    (9905 / 10000 ≤ gateU (1 / 20) (1 / 10) 1 0 tableReq 27 ∧ gateU (1 / 20) (1 / 10) 1 0 tableReq 27 < 9915 / 10000) ∧
    (∀ t, t ≤ 60 → S t ≤ S 27) ∧ (7635 / 10000 ≤ S 27 ∧ S 27 < 7645 / 10000) := by
  have u0 : gateU (1 / 20) (1 / 10) 1 0 tableReq 0 = 0 := by simp [gateU]
  have x0 : S 0 = 0 := hS0
  have a0 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 0 = (1 / 2 : ℝ) := by
    rw [gateAdm, u0]; norm_num [tableReq]
  have u1 : gateU (1 / 20) (1 / 10) 1 0 tableReq 1 = (1 / 20 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 0).trans ?_
    rw [u0, a0]; norm_num
  have x1 : S 1 = (9 / 200 : ℝ) := by
    refine (hS 0).trans ?_
    rw [x0, a0]; norm_num
  have a1 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 1 = (1 / 2 : ℝ) := by
    rw [gateAdm, u1]; norm_num [tableReq]
  have u2 : gateU (1 / 20) (1 / 10) 1 0 tableReq 2 = (39 / 400 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 1).trans ?_
    rw [u1, a1]; norm_num
  have x2 : S 2 = (1637 / 20000 : ℝ) := by
    refine (hS 1).trans ?_
    rw [x1, a1]; norm_num
  have a2 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 2 = (1 / 2 : ℝ) := by
    rw [gateAdm, u2]; norm_num [tableReq]
  have u3 : gateU (1 / 20) (1 / 10) 1 0 tableReq 3 = (1141 / 8000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 2).trans ?_
    rw [u2, a2]; norm_num
  have x3 : S 3 = (45103 / 400000 : ℝ) := by
    refine (hS 2).trans ?_
    rw [x2, a2]; norm_num
  have a3 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 3 = (1 / 2 : ℝ) := by
    rw [gateAdm, u3]; norm_num [tableReq]
  have u4 : gateU (1 / 20) (1 / 10) 1 0 tableReq 4 = (29679 / 160000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 3).trans ?_
    rw [u3, a3]; norm_num
  have x4 : S 4 = (3119841 / 20000000 : ℝ) := by
    refine (hS 3).trans ?_
    rw [x3, a3]; norm_num
  have a4 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 4 = (1 / 2 : ℝ) := by
    rw [gateAdm, u4]; norm_num [tableReq]
  have u5 : gateU (1 / 20) (1 / 10) 1 0 tableReq 5 = (723901 / 3200000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 4).trans ?_
    rw [u4, a4]; norm_num
  have x5 : S 5 = (380145213 / 2000000000 : ℝ) := by
    refine (hS 4).trans ?_
    rw [x4, a4]; norm_num
  have a5 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 5 = (1 / 2 : ℝ) := by
    rw [gateAdm, u5]; norm_num [tableReq]
  have u6 : gateU (1 / 20) (1 / 10) 1 0 tableReq 6 = (16954119 / 64000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 5).trans ?_
    rw [u5, a5]; norm_num
  have x6 : S 6 = (8822759047 / 40000000000 : ℝ) := by
    refine (hS 5).trans ?_
    rw [x5, a5]; norm_num
  have a6 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 6 = (1 / 2 : ℝ) := by
    rw [gateAdm, u6]; norm_num [tableReq]
  have u7 : gateU (1 / 20) (1 / 10) 1 0 tableReq 7 = (386128261 / 1280000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 6).trans ?_
    rw [u6, a6]; norm_num
  have x7 : S 7 = (484669675209 / 2000000000000 : ℝ) := by
    refine (hS 6).trans ?_
    rw [x6, a6]; norm_num
  have a7 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 7 = (1 / 2 : ℝ) := by
    rw [gateAdm, u7]; norm_num [tableReq]
  have u8 : gateU (1 / 20) (1 / 10) 1 0 tableReq 8 = (8616436959 / 25600000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 7).trans ?_
    rw [u7, a7]; norm_num
  have x8 : S 8 = (55074279794437 / 200000000000000 : ℝ) := by
    refine (hS 7).trans ?_
    rw [x7, a7]; norm_num
  have a8 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 8 = (1 / 2 : ℝ) := by
    rw [gateAdm, u8]; norm_num [tableReq]
  have u9 : gateU (1 / 20) (1 / 10) 1 0 tableReq 9 = (189312302221 / 512000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 8).trans ?_
    rw [u8, a8]; norm_num
  have x9 : S 9 = (1226411316094303 / 4000000000000000 : ℝ) := by
    refine (hS 8).trans ?_
    rw [x8, a8]; norm_num
  have a9 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 9 = (1 / 2 : ℝ) := by
    rw [gateAdm, u9]; norm_num [tableReq]
  have u10 : gateU (1 / 20) (1 / 10) 1 0 tableReq 10 = (4108933742199 / 10240000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 9).trans ?_
    rw [u9, a9]; norm_num
  have x10 : S 10 = (65641331856432241 / 200000000000000000 : ℝ) := by
    refine (hS 9).trans ?_
    rw [x9, a9]; norm_num
  have a10 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 10 = (1 / 2 : ℝ) := by
    rw [gateAdm, u10]; norm_num [tableReq]
  have u11 : gateU (1 / 20) (1 / 10) 1 0 tableReq 11 = (88309741101781 / 204800000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 10).trans ?_
    rw [u10, a10]; norm_num
  have x11 : S 11 = (6804643862648198413 / 20000000000000000000 : ℝ) := by
    refine (hS 10).trans ?_
    rw [x10, a10]; norm_num
  have a11 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 11 = (1 / 2 : ℝ) := by
    rw [gateAdm, u11]; norm_num [tableReq]
  have u12 : gateU (1 / 20) (1 / 10) 1 0 tableReq 12 = (1882685080933839 / 4096000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 11).trans ?_
    rw [u11, a11]; norm_num
  have x12 : S 12 = (149288233390315769847 / 400000000000000000000 : ℝ) := by
    refine (hS 11).trans ?_
    rw [x11, a11]; norm_num
  have a12 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 12 = (1 / 2 : ℝ) := by
    rw [gateAdm, u12]; norm_num [tableReq]
  have u13 : gateU (1 / 20) (1 / 10) 1 0 tableReq 13 = (39867016537742941 / 81920000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 12).trans ?_
    rw [u12, a12]; norm_num
  have x13 : S 13 = (7916546969344841182809 / 20000000000000000000000 : ℝ) := by
    refine (hS 12).trans ?_
    rw [x12, a12]; norm_num
  have a13 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 13 = (1 / 2 : ℝ) := by
    rw [gateAdm, u13]; norm_num [tableReq]
  have u14 : gateU (1 / 20) (1 / 10) 1 0 tableReq 14 = (839393314217115879 / 1638400000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 13).trans ?_
    rw [u13, a13]; norm_num
  have x14 : S 14 = (816238868149070230001237 / 2000000000000000000000000 : ℝ) := by
    refine (hS 13).trans ?_
    rw [x13, a13]; norm_num
  have a14 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 14 = (1 / 2 : ℝ) := by
    rw [gateAdm, u14]; norm_num [tableReq]
  have u15 : gateU (1 / 20) (1 / 10) 1 0 tableReq 15 = (17586872970125201701 / 32768000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 14).trans ?_
    rw [u14, a14]; norm_num
  have x15 : S 15 = (16908538494832334370023503 / 40000000000000000000000000 : ℝ) := by
    refine (hS 14).trans ?_
    rw [x14, a14]; norm_num
  have a15 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 15 = (1 / 2 : ℝ) := by
    rw [gateAdm, u15]; norm_num [tableReq]
  have u16 : gateU (1 / 20) (1 / 10) 1 0 tableReq 16 = (366918586432378832319 / 655360000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 15).trans ?_
    rw [u15, a15]; norm_num
  have x16 : S 16 = (894701309257119715391104641 / 2000000000000000000000000000 : ℝ) := by
    refine (hS 15).trans ?_
    rw [x15, a15]; norm_num
  have a16 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 16 = (1 / 2 : ℝ) := by
    rw [gateAdm, u16]; norm_num [tableReq]
  have u17 : gateU (1 / 20) (1 / 10) 1 0 tableReq 17 = (7626813142215197814061 / 13107200000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 16).trans ?_
    rw [u16, a16]; norm_num
  have x17 : S 17 = (92207221760912133531372731613 / 200000000000000000000000000000 : ℝ) := by
    refine (hS 16).trans ?_
    rw [x16, a16]; norm_num
  have a17 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 17 = (1 / 2 : ℝ) := by
    rw [gateAdm, u17]; norm_num [tableReq]
  have u18 : gateU (1 / 20) (1 / 10) 1 0 tableReq 18 = (158016649702088758467159 / 262144000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 17).trans ?_
    rw [u17, a17]; norm_num
  have x18 : S 18 = (1911937213457330537096081900647 / 4000000000000000000000000000000 : ℝ) := by
    refine (hS 17).trans ?_
    rw [x17, a17]; norm_num
  have a18 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 18 = (1 / 2 : ℝ) := by
    rw [gateAdm, u18]; norm_num [tableReq]
  have u19 : gateU (1 / 20) (1 / 10) 1 0 tableReq 19 = (3264460344339686410876021 / 5242880000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 18).trans ?_
    rw [u18, a18]; norm_num
  have x19 : S 19 = (96861049032494535243515849330409 / 200000000000000000000000000000000 : ℝ) := by
    refine (hS 18).trans ?_
    rw [x18, a18]; norm_num
  have a19 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 19 = (1 / 2 : ℝ) := by
    rw [gateAdm, u19]; norm_num [tableReq]
  have u20 : gateU (1 / 20) (1 / 10) 1 0 tableReq 20 = (67267626542454041806644399 / 104857600000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 19).trans ?_
    rw [u19, a19]; norm_num
  have x20 : S 20 = (10008077560021991777646973987728037 / 20000000000000000000000000000000000 : ℝ) := by
    refine (hS 19).trans ?_
    rw [x19, a19]; norm_num
  have a20 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 20 = (9 / 10 : ℝ) := by
    rw [gateAdm, u20]; norm_num [tableReq]
  have u21 : gateU (1 / 20) (1 / 10) 1 0 tableReq 21 = (1466828584306626794326243581 / 2097152000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 20).trans ?_
    rw [u20, a20]; norm_num
  have x21 : S 21 = (222553473640417843775292505766832703 / 400000000000000000000000000000000000 : ℝ) := by
    refine (hS 20).trans ?_
    rw [x20, a20]; norm_num
  have a21 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 21 = (9 / 10 : ℝ) := by
    rw [gateAdm, u21]; norm_num [tableReq]
  have u22 : gateU (1 / 20) (1 / 10) 1 0 tableReq 22 = (31644616701825909092198628039 / 41943040000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 21).trans ?_
    rw [u21, a21]; norm_num
  have x22 : S 22 = (11900013261099638657438747771041137041 / 20000000000000000000000000000000000000 : ℝ) := by
    refine (hS 21).trans ?_
    rw [x21, a21]; norm_num
  have a22 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 22 = (9 / 10 : ℝ) := by
    rw [gateAdm, u22]; norm_num [tableReq]
  have u23 : gateU (1 / 20) (1 / 10) 1 0 tableReq 23 = (676745189334692272751773932741 / 838860800000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 22).trans ?_
    rw [u22, a22]; norm_num
  have x23 : S 23 = (1232701233282266395141803542706825744813 / 2000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 22).trans ?_
    rw [x22, a22]; norm_num
  have a23 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 23 = (9 / 10 : ℝ) := by
    rw [gateAdm, u23]; norm_num [tableReq]
  have u24 : gateU (1 / 20) (1 / 10) 1 0 tableReq 24 = (14368108037359153182283704722079 / 16777216000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 23).trans ?_
    rw [u23, a23]; norm_num
  have x24 : S 24 = (27021323432363061507694267311429689151447 / 40000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 23).trans ?_
    rw [x23, a23]; norm_num
  have a24 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 24 = (9 / 10 : ℝ) := by
    rw [gateAdm, u24]; norm_num [tableReq]
  have u25 : gateU (1 / 20) (1 / 10) 1 0 tableReq 25 = (303193041509823910463390389719501 / 335544320000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 24).trans ?_
    rw [u24, a24]; norm_num
  have x25 : S 25 = (1432002201321063890861630563637195390118009 / 2000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 24).trans ?_
    rw [x24, a24]; norm_num
  have a25 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 25 = (9 / 10 : ℝ) := by
    rw [gateAdm, u25]; norm_num [tableReq]
  have u26 : gateU (1 / 20) (1 / 10) 1 0 tableReq 26 = (6364647564686654298804417404670519 / 6710886400000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 25).trans ?_
    rw [u25, a25]; norm_num
  have x26 : S 26 = (147576204722858941850131642418259171280974837 / 200000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 25).trans ?_
    rw [x25, a25]; norm_num
  have a26 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 26 = (9 / 10 : ℝ) := by
    rw [gateAdm, u26]; norm_num [tableReq]
  have u27 : gateU (1 / 20) (1 / 10) 1 0 tableReq 27 = (133007899249046431677283930688739861 / 134217728000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 26).trans ?_
    rw [u26, a26]; norm_num
  have x27 : S 27 = (3055947889734319895152501205946924254338521903 / 4000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 26).trans ?_
    rw [x26, a26]; norm_num
  have a27 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 27 = (0 : ℝ) := by
    rw [gateAdm, u27]; norm_num [tableReq]
  have u28 : gateU (1 / 20) (1 / 10) 1 0 tableReq 28 = (2527150085731882201868394683086057359 / 2684354560000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 27).trans ?_
    rw [u27, a27]; norm_num
  have x28 : S 28 = (143629550817513035072167556679505439953910529441 / 200000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 27).trans ?_
    rw [x27, a27]; norm_num
  have a28 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 28 = (9 / 10 : ℝ) := by
    rw [gateAdm, u28]; norm_num [tableReq]
  have u29 : gateU (1 / 20) (1 / 10) 1 0 tableReq 29 = (52847689836905761835499498978635089821 / 53687091200000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 28).trans ?_
    rw [u28, a28]; norm_num
  have x29 : S 29 = (14977548226028712261711582771194005915713679238013 / 20000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 28).trans ?_
    rw [x28, a28]; norm_num
  have a29 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 29 = (0 : ℝ) := by
    rw [gateAdm, u29]; norm_num [tableReq]
  have u30 : gateU (1 / 20) (1 / 10) 1 0 tableReq 30 = (1004106106901209474874490480594066706599 / 1073741824000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 29).trans ?_
    rw [u29, a29]; norm_num
  have x30 : S 30 = (284573416294545532972520072652686112398559905522247 / 400000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 29).trans ?_
    rw [x29, a29]; norm_num
  have a30 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 30 = (9 / 10 : ℝ) := by
    rw [gateAdm, u30]; norm_num [tableReq]
  have u31 : gateU (1 / 20) (1 / 10) 1 0 tableReq 31 = (21010751314322980022615319131287267425381 / 21474836480000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 30).trans ?_
    rw [u30, a30]; norm_num
  have x31 : S 31 = (14634950565843640049708443414676247282732315559545609 / 20000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 30).trans ?_
    rw [x30, a30]; norm_num
  have a31 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 31 = (0 : ℝ) := by
    rw [gateAdm, u31]; norm_num [tableReq]
  have u32 : gateU (1 / 20) (1 / 10) 1 0 tableReq 32 = (399204274972136620429691063494458081082239 / 429496729600000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 31).trans ?_
    rw [u31, a31]; norm_num
  have x32 : S 32 = (1361050402623458524622885237564890997294105347037741637 / 2000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 31).trans ?_
    rw [x31, a31]; norm_num
  have a32 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 32 = (9 / 10 : ℝ) := by
    rw [gateAdm, u32]; norm_num [tableReq]
  have u33 : gateU (1 / 20) (1 / 10) 1 0 tableReq 33 = (8357975337750595788164130206394703540562541 / 8589934592000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 32).trans ?_
    rw [u32, a32]; norm_num
  have x33 : S 33 = (29099957649845711967834819513732928948588001593717091103 / 40000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 32).trans ?_
    rw [x32, a32]; norm_num
  have a33 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 33 = (0 : ℝ) := by
    rw [gateAdm, u33]; norm_num [tableReq]
  have u34 : gateU (1 / 20) (1 / 10) 1 0 tableReq 34 = (158801531417261319975118473921499367270688279 / 171798691840000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 33).trans ?_
    rw [u33, a33]; norm_num
  have x34 : S 34 = (1367698009542748462488236517145447660583636074904703281841 / 2000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 33).trans ?_
    rw [x33, a33]; norm_num
  have a34 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 34 = (9 / 10 : ℝ) := by
    rw [gateAdm, u34]; norm_num [tableReq]
  have u35 : gateU (1 / 20) (1 / 10) 1 0 tableReq 35 = (3326466742239965079527251004508487978143077301 / 3435973836800000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 34).trans ?_
    rw [u34, a34]; norm_num
  have x35 : S 35 = (139795914887475607011405996094526632434278154966137405211213 / 200000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 34).trans ?_
    rw [x34, a34]; norm_num
  have a35 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 35 = (1 / 5 : ℝ) := by
    rw [gateAdm, u35]; norm_num [tableReq]
  have u36 : gateU (1 / 20) (1 / 10) 1 0 tableReq 36 = (64577257637279336511017769085661271584718468719 / 68719476736000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 35).trans ?_
    rw [u35, a35]; norm_num
  have x36 : S 36 = (2736122382862036533216713925796006016251284944356610699013047 / 4000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 35).trans ?_
    rw [x35, a35]; norm_num
  have a36 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 36 = (1 / 5 : ℝ) := by
    rw [gateAdm, u36]; norm_num [tableReq]
  have u37 : gateU (1 / 20) (1 / 10) 1 0 tableReq 37 = (1254455685802707393709337612627564160109650905661 / 1374389534720000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 36).trans ?_
    rw [u36, a36]; norm_num
  have x37 : S 37 = (132197751994515717061185554512412282763810392384760702853613209 / 200000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 36).trans ?_
    rw [x36, a36]; norm_num
  have a37 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 37 = (1 / 5 : ℝ) := by
    rw [gateAdm, u37]; norm_num [tableReq]
  have u38 : gateU (1 / 20) (1 / 10) 1 0 tableReq 38 = (24384413844139440480477414639923719042083367207559 / 27487790694400000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 37).trans ?_
    rw [u37, a37]; norm_num
  have x38 : S 38 = (12614390935489961686690256569654342297034366491782745365386028437 / 20000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 37).trans ?_
    rw [x37, a37]; norm_num
  have a38 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 38 = (1 / 5 : ℝ) := by
    rw [gateAdm, u38]; norm_num [tableReq]
  have u39 : gateU (1 / 20) (1 / 10) 1 0 tableReq 39 = (474298979316409369129070878158550661799583976943621 / 549755813888000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 38).trans ?_
    rw [u38, a38]; norm_num
  have x39 : S 39 = (245273427774309272047114874823432503643652963343872161942334540303 / 400000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 38).trans ?_
    rw [x38, a38]; norm_num
  have a39 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 39 = (1 / 5 : ℝ) := by
    rw [gateAdm, u39]; norm_num [tableReq]
  have u40 : gateU (1 / 20) (1 / 10) 1 0 tableReq 40 = (9231582932566978013452346685012462574192095561928799 / 10995116277760000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 39).trans ?_
    rw [u39, a39]; norm_num
  have x40 : S 40 = (11927851105392535786214399116701327671251689277161991611289723394241 / 20000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 39).trans ?_
    rw [x39, a39]; norm_num
  have a40 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 40 = (1 / 5 : ℝ) := by
    rw [gateAdm, u40]; norm_num [tableReq]
  have u41 : gateU (1 / 20) (1 / 10) 1 0 tableReq 41 = (179798122229876582255594587015236788909649815676647181 / 219902325555200000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 40).trans ?_
    rw [u40, a40]; norm_num
  have x41 : S 41 = (1145290152801505828117939117853223473426407102776065219849944275664413 / 2000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 40).trans ?_
    rw [x40, a40]; norm_num
  have a41 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 41 = (1 / 5 : ℝ) := by
    rw [gateAdm, u41]; norm_num [tableReq]
  have u42 : gateU (1 / 20) (1 / 10) 1 0 tableReq 42 = (3504125252589735062856297153289498989283346497856296439 / 4398046511104000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 41).trans ?_
    rw [u41, a41]; norm_num
  have x42 : S 42 = (22400512903228610734240843239211245995101734952745239177148941237623847 / 40000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 41).trans ?_
    rw [x41, a41]; norm_num
  have a42 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 42 = (1 / 5 : ℝ) := by
    rw [gateAdm, u42]; norm_num [tableReq]
  have u43 : gateU (1 / 20) (1 / 10) 1 0 tableReq 43 = (68337598403646566194269645912500480796383583459269632341 / 87960930222080000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 42).trans ?_
    rw [u42, a42]; norm_num
  have x43 : S 43 = (1080824106451744704509319632242928561769781542779026241326000238168320809 / 2000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 42).trans ?_
    rw [x42, a42]; norm_num
  have a43 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 43 = (1 / 5 : ℝ) := by
    rw [gateAdm, u43]; norm_num [tableReq]
  have u44 : gateU (1 / 20) (1 / 10) 1 0 tableReq 44 = (1333598741758116757691123272337509135131288085726123014479 / 1759218604441600000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 43).trans ?_
    rw [u43, a43]; norm_num
  have x44 : S 44 = (104516641900012257519366725798592356244589683478449440443318022149653835237 / 200000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 43).trans ?_
    rw [x43, a43]; norm_num
  have a44 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 44 = (1 / 5 : ℝ) := by
    rw [gateAdm, u44]; norm_num [tableReq]
  have u45 : gateU (1 / 20) (1 / 10) 1 0 tableReq 45 = (26042063535180858396131342174412673567494473628796337275101 / 35184372088832000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 44).trans ?_
    rw [u44, a44]; norm_num
  have x45 : S 45 = (2057816196100232892867967790173254768647203986090539368423042420843422869503 / 4000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 44).trans ?_
    rw [x44, a44]; norm_num
  have a45 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 45 = (7 / 10 : ℝ) := by
    rw [gateAdm, u45]; norm_num [tableReq]
  have u46 : gateU (1 / 20) (1 / 10) 1 0 tableReq 46 = (544057328092801109526495501313840797782394998947130408226919 / 703687441776640000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 45).trans ?_
    rw [u45, a45]; norm_num
  have x46 : S 46 = (107917361216710945964794486138142974126418587346255350315882993779640874866641 / 200000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 45).trans ?_
    rw [x45, a45]; norm_num
  have a46 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 46 = (7 / 10 : ℝ) := by
    rw [gateAdm, u46]; norm_num [tableReq]
  have u47 : gateU (1 / 20) (1 / 10) 1 0 tableReq 47 = (11322251652250517081003414524962975157865504979995477756311461 / 14073748835532800000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 46).trans ?_
    rw [u46, a46]; norm_num
  have x47 : S 47 = (11016314593154117974725887210847296593756928623201747579377118421506601362597613 / 20000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 46).trans ?_
    rw [x46, a46]; norm_num
  have a47 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 47 = (7 / 10 : ℝ) := by
    rw [gateAdm, u47]; norm_num [tableReq]
  have u48 : gateU (1 / 20) (1 / 10) 1 0 tableReq 48 = (234826029762505744539064875974296527999444594619914077369917759 / 281474976710656000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 47).trans ?_
    rw [u47, a47]; norm_num
  have x48 : S 48 = (237309977269928241519791857006098635281381643840833204008165250008625425889354647 / 400000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 47).trans ?_
    rw [x47, a47]; norm_num
  have a48 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 48 = (7 / 10 : ℝ) := by
    rw [gateAdm, u48]; norm_num [tableReq]
  have u49 : gateU (1 / 20) (1 / 10) 1 0 tableReq 49 = (4855759532882527546242232643511634031989447297778367470028437421 / 5629499534213120000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 48).trans ?_
    rw [u48, a48]; norm_num
  have x49 : S 49 = (12413568931686627351430217279286635858224937260519160588383766750405395016799668409 / 20000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 48).trans ?_
    rw [x48, a48]; norm_num
  have a49 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 49 = (7 / 10 : ℝ) := by
    rw [gateAdm, u49]; norm_num [tableReq]
  have u50 : gateU (1 / 20) (1 / 10) 1 0 tableReq 50 = (100140730472666391378602420226721046607799498657788981930540310999 / 112589990684262400000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 49).trans ?_
    rw [u49, a49]; norm_num
  have x50 : S 50 = (1266461910646856343683010206973657134814919165228281934719690307787701736562369162037 / 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 49).trans ?_
    rw [x49, a49]; norm_num
  have a50 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 50 = (7 / 10 : ℝ) := by
    rw [gateAdm, u50]; norm_num [tableReq]
  have u51 : gateU (1 / 20) (1 / 10) 1 0 tableReq 51 = (2060299865938628796193445984307699885548190474497990656680265908981 / 2251799813685248000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 50).trans ?_
    rw [u50, a50]; norm_num
  have x51 : S 51 = (26022776302290270529977193932499485561483464139337356759674115847966332994685014078703 / 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 50).trans ?_
    rw [x50, a50]; norm_num
  have a51 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 51 = (7 / 10 : ℝ) := by
    rw [gateAdm, u51]; norm_num [tableReq]
  have u52 : gateU (1 / 20) (1 / 10) 1 0 tableReq 52 = (42298217191993294327675473701846297825415619015461822476925052270639 / 45035996273704960000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 51).trans ?_
    rw [u51, a51]; norm_num
  have x52 : S 52 = (1363070486207642714908928114827475821389722814548855767704683444854417650750195661699041 / 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 51).trans ?_
    rw [x51, a51]; norm_num
  have a52 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 52 = (7 / 10 : ℝ) := by
    rw [gateAdm, u52]; norm_num [tableReq]
  have u53 : gateU (1 / 20) (1 / 10) 1 0 tableReq 53 = (866716521431059536225834000335079658682896761293774627061575993142141 / 900719925474099200000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 52).trans ?_
    rw [u52, a52]; norm_num
  have x53 : S 53 = (139365555217310772486530314678955251389244221753043586396535560371460841519768196538010813 / 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 52).trans ?_
    rw [x52, a52]; norm_num
  have a53 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 53 = (7 / 10 : ℝ) := by
    rw [gateAdm, u53]; norm_num [tableReq]
  have u54 : gateU (1 / 20) (1 / 10) 1 0 tableReq 54 = (17728621802853870068290846006366513514975038464581717914169943869700679 / 18014398509481984000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 53).trans ?_
    rw [u53, a53]; norm_num
  have x54 : S 54 = (2871945549128904677244075978900149776395640213307828141534175647057755988875595734222205447 / 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 53).trans ?_
    rw [x53, a53]; norm_num
  have a54 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 54 = (0 : ℝ) := by
    rw [gateAdm, u54]; norm_num [tableReq]
  have u55 : gateU (1 / 20) (1 / 10) 1 0 tableReq 55 = (336843814254223531297526074120963756784525730827052640369228933524312901 / 360287970189639680000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 54).trans ?_
    rw [u54, a54]; norm_num
  have x55 : S 55 = (134981440809058519830471571008307039490595090025467922652106255411714531477152999508443656009 / 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 54).trans ?_
    rw [x54, a54]; norm_num
  have a55 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 55 = (7 / 10 : ℝ) := by
    rw [gateAdm, u55]; norm_num [tableReq]
  have u56 : gateU (1 / 20) (1 / 10) 1 0 tableReq 56 = (6904435629095742646652995408298311378905988885714000167015349736961945119 / 7205759403792793600000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 55).trans ?_
    rw [u55, a55]; norm_num
  have x56 : S 56 = (13953273995242442344233856103772554672625343372368516806645881753289451427375228954285260008837 / 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 55).trans ?_
    rw [x55, a55]; norm_num
  have a56 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 56 = (7 / 10 : ℝ) := by
    rw [gateAdm, u56]; norm_num [tableReq]
  have u57 : gateU (1 / 20) (1 / 10) 1 0 tableReq 57 = (141272340118129021326406912757667916199213788828566003173291645002276957261 / 144115188075855872000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 56).trans ?_
    rw [u56, a56]; norm_num
  have x57 : S 57 = (290312205909606404540443265971678538779881524075001819326271753312499577120129350131419940167903 / 400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 56).trans ?_
    rw [x56, a56]; norm_num
  have a57 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 57 = (0 : ℝ) := by
    rw [gateAdm, u57]; norm_num [tableReq]
  have u58 : gateU (1 / 20) (1 / 10) 1 0 tableReq 58 = (2684174462244451405201731342395690407785061987742754060292541255043262187959 / 2882303761517117440000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 57).trans ?_
    rw [u57, a57]; norm_num
  have x58 : S 58 = (13644673677751501013400833500668891322654431631525085508334772405687480124646079456176737187891441 / 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 57).trans ?_
    rw [x57, a57]; norm_num
  have a58 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 58 = (7 / 10 : ℝ) := by
    rw [gateAdm, u58]; norm_num [tableReq]
  have u59 : gateU (1 / 20) (1 / 10) 1 0 tableReq 59 = (55034540048768541114832895505518117747916177767112327145558283845821981571221 / 57646075230342348800000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 58).trans ?_
    rw [u58, a58]; norm_num
  have x59 : S 59 = (1366954652030889594246277515562206893006862141731832952275133833728935651592085389424436558473904013 / 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 58).trans ?_
    rw [x58, a58]; norm_num
  have a59 : gateAdm (1 / 20) (1 / 10) 1 0 tableReq 59 = (7 / 10 : ℝ) := by
    rw [gateAdm, u59]; norm_num [tableReq]
  have u60 : gateU (1 / 20) (1 / 10) 1 0 tableReq 60 = (1126360766249081569501825014604844237210407377575134215765607393070617649853199 / 1152921504606846976000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (gateU_succ (1 / 20) (1 / 10) 1 0 tableReq 59).trans ?_
    rw [u59, a59]; norm_num
  have x60 : S 60 = (28772138388586902290679272795681930967130380692904826093227542840849777380249622399064294611004176247 / 40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    refine (hS 59).trans ?_
    rw [x59, a59]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    interval_cases t
    · rw [a0]; norm_num
    · rw [a1]; norm_num
    · rw [a2]; norm_num
    · rw [a3]; norm_num
    · rw [a4]; norm_num
    · rw [a5]; norm_num
    · rw [a6]; norm_num
    · rw [a7]; norm_num
    · rw [a8]; norm_num
    · rw [a9]; norm_num
    · rw [a10]; norm_num
    · rw [a11]; norm_num
    · rw [a12]; norm_num
    · rw [a13]; norm_num
    · rw [a14]; norm_num
    · rw [a15]; norm_num
    · rw [a16]; norm_num
    · rw [a17]; norm_num
    · rw [a18]; norm_num
    · rw [a19]; norm_num
    · rw [a20]; norm_num
    · rw [a21]; norm_num
    · rw [a22]; norm_num
    · rw [a23]; norm_num
    · rw [a24]; norm_num
    · rw [a25]; norm_num
    · rw [a26]; norm_num
    · rw [a27]; norm_num
    · rw [a28]; norm_num
    · rw [a29]; norm_num
    · rw [a30]; norm_num
    · rw [a31]; norm_num
    · rw [a32]; norm_num
    · rw [a33]; norm_num
    · rw [a34]; norm_num
    · rw [a35]; norm_num
    · rw [a36]; norm_num
    · rw [a37]; norm_num
    · rw [a38]; norm_num
    · rw [a39]; norm_num
    · rw [a40]; norm_num
    · rw [a41]; norm_num
    · rw [a42]; norm_num
    · rw [a43]; norm_num
    · rw [a44]; norm_num
    · rw [a45]; norm_num
    · rw [a46]; norm_num
    · rw [a47]; norm_num
    · rw [a48]; norm_num
    · rw [a49]; norm_num
    · rw [a50]; norm_num
    · rw [a51]; norm_num
    · rw [a52]; norm_num
    · rw [a53]; norm_num
    · rw [a54]; norm_num
    · rw [a55]; norm_num
    · rw [a56]; norm_num
    · rw [a57]; norm_num
    · rw [a58]; norm_num
    · rw [a59]; norm_num
  · intro t ht
    interval_cases t
    · rw [u0, u27]; norm_num
    · rw [u1, u27]; norm_num
    · rw [u2, u27]; norm_num
    · rw [u3, u27]; norm_num
    · rw [u4, u27]; norm_num
    · rw [u5, u27]; norm_num
    · rw [u6, u27]; norm_num
    · rw [u7, u27]; norm_num
    · rw [u8, u27]; norm_num
    · rw [u9, u27]; norm_num
    · rw [u10, u27]; norm_num
    · rw [u11, u27]; norm_num
    · rw [u12, u27]; norm_num
    · rw [u13, u27]; norm_num
    · rw [u14, u27]; norm_num
    · rw [u15, u27]; norm_num
    · rw [u16, u27]; norm_num
    · rw [u17, u27]; norm_num
    · rw [u18, u27]; norm_num
    · rw [u19, u27]; norm_num
    · rw [u20, u27]; norm_num
    · rw [u21, u27]; norm_num
    · rw [u22, u27]; norm_num
    · rw [u23, u27]; norm_num
    · rw [u24, u27]; norm_num
    · rw [u25, u27]; norm_num
    · rw [u26, u27]; norm_num
    · exact le_refl _
    · rw [u28, u27]; norm_num
    · rw [u29, u27]; norm_num
    · rw [u30, u27]; norm_num
    · rw [u31, u27]; norm_num
    · rw [u32, u27]; norm_num
    · rw [u33, u27]; norm_num
    · rw [u34, u27]; norm_num
    · rw [u35, u27]; norm_num
    · rw [u36, u27]; norm_num
    · rw [u37, u27]; norm_num
    · rw [u38, u27]; norm_num
    · rw [u39, u27]; norm_num
    · rw [u40, u27]; norm_num
    · rw [u41, u27]; norm_num
    · rw [u42, u27]; norm_num
    · rw [u43, u27]; norm_num
    · rw [u44, u27]; norm_num
    · rw [u45, u27]; norm_num
    · rw [u46, u27]; norm_num
    · rw [u47, u27]; norm_num
    · rw [u48, u27]; norm_num
    · rw [u49, u27]; norm_num
    · rw [u50, u27]; norm_num
    · rw [u51, u27]; norm_num
    · rw [u52, u27]; norm_num
    · rw [u53, u27]; norm_num
    · rw [u54, u27]; norm_num
    · rw [u55, u27]; norm_num
    · rw [u56, u27]; norm_num
    · rw [u57, u27]; norm_num
    · rw [u58, u27]; norm_num
    · rw [u59, u27]; norm_num
    · rw [u60, u27]; norm_num
  · rw [u27]; norm_num
  · intro t ht
    interval_cases t
    · rw [x0, x27]; norm_num
    · rw [x1, x27]; norm_num
    · rw [x2, x27]; norm_num
    · rw [x3, x27]; norm_num
    · rw [x4, x27]; norm_num
    · rw [x5, x27]; norm_num
    · rw [x6, x27]; norm_num
    · rw [x7, x27]; norm_num
    · rw [x8, x27]; norm_num
    · rw [x9, x27]; norm_num
    · rw [x10, x27]; norm_num
    · rw [x11, x27]; norm_num
    · rw [x12, x27]; norm_num
    · rw [x13, x27]; norm_num
    · rw [x14, x27]; norm_num
    · rw [x15, x27]; norm_num
    · rw [x16, x27]; norm_num
    · rw [x17, x27]; norm_num
    · rw [x18, x27]; norm_num
    · rw [x19, x27]; norm_num
    · rw [x20, x27]; norm_num
    · rw [x21, x27]; norm_num
    · rw [x22, x27]; norm_num
    · rw [x23, x27]; norm_num
    · rw [x24, x27]; norm_num
    · rw [x25, x27]; norm_num
    · rw [x26, x27]; norm_num
    · exact le_refl _
    · rw [x28, x27]; norm_num
    · rw [x29, x27]; norm_num
    · rw [x30, x27]; norm_num
    · rw [x31, x27]; norm_num
    · rw [x32, x27]; norm_num
    · rw [x33, x27]; norm_num
    · rw [x34, x27]; norm_num
    · rw [x35, x27]; norm_num
    · rw [x36, x27]; norm_num
    · rw [x37, x27]; norm_num
    · rw [x38, x27]; norm_num
    · rw [x39, x27]; norm_num
    · rw [x40, x27]; norm_num
    · rw [x41, x27]; norm_num
    · rw [x42, x27]; norm_num
    · rw [x43, x27]; norm_num
    · rw [x44, x27]; norm_num
    · rw [x45, x27]; norm_num
    · rw [x46, x27]; norm_num
    · rw [x47, x27]; norm_num
    · rw [x48, x27]; norm_num
    · rw [x49, x27]; norm_num
    · rw [x50, x27]; norm_num
    · rw [x51, x27]; norm_num
    · rw [x52, x27]; norm_num
    · rw [x53, x27]; norm_num
    · rw [x54, x27]; norm_num
    · rw [x55, x27]; norm_num
    · rw [x56, x27]; norm_num
    · rw [x57, x27]; norm_num
    · rw [x58, x27]; norm_num
    · rw [x59, x27]; norm_num
    · rw [x60, x27]; norm_num
  · rw [x27]; norm_num

/-- **The worked zero-recovery budget.** With `sStar = 1` and `g_hi = 1/10`, an initial upper stock `4/5` leaves a
lifetime exposure of `(1 − 4/5) / (1/10) = 2`, not the `1 / (1/10) = 10` of an empty start; and a gate that admits
`1/2` a round from `4/5` with no recovery keeps the total admitted at most `2` in every round. -/
theorem worked_zero_recovery :
    ((1 : ℝ) - 4 / 5) / (1 / 10) = 2 ∧ (1 : ℝ) / (1 / 10) = 10 ∧
    (∀ (U e : ℕ → ℝ), U 0 = 4 / 5 → (∀ t, U (t + 1) = U t + 1 / 10 * e t) → (∀ t, U t + 1 / 10 * e t ≤ 1) →
      ∀ t, ∑ k ∈ Finset.range t, e k ≤ 2) := by
  refine ⟨by norm_num, by norm_num, fun U e hU0 hU hgate t => ?_⟩
  have := (zero_recovery_budget U e (1 / 10) 1 (by norm_num) hU (by rw [hU0]; norm_num) hgate).2 t
  rw [hU0] at this
  norm_num at this
  linarith

/-- **The worked alarm** (examples/stock_gate.out, part 3). `v = 1/20`, `ℓ = 3`: `x_a = 1 − v · (ℓ + 1) = 4/5`, and
`1 − v · ℓ = 17/20`. The script's path, with no recovery and `1/20` added a round until exposure stops after round
`20`, is `min t 20 / 20`: it rises by at most `1/20` a round and not after round `20`, is at most `4/5` before round
`17`, exceeds it in round `17` (so the alarm is due by the end of round `20`), and peaks at `1`. With the alarm level
`17/20` instead, the path `min t 21 / 20` exceeds it first in round `18`, may run to round `21`, and reaches `21/20`. -/
theorem worked_alarm :
    (1 : ℝ) - 1 / 20 * (((3 : ℕ) : ℝ) + 1) = 4 / 5 ∧ (1 : ℝ) - 1 / 20 * ((3 : ℕ) : ℝ) = 17 / 20 ∧
    (∀ t : ℕ, ((min (t + 1) 20 : ℕ) : ℝ) / 20 ≤ ((min t 20 : ℕ) : ℝ) / 20 + 1 / 20) ∧
    (∀ t : ℕ, 20 ≤ t → ((min (t + 1) 20 : ℕ) : ℝ) / 20 ≤ ((min t 20 : ℕ) : ℝ) / 20) ∧
    (∀ t : ℕ, t < 17 → ((min t 20 : ℕ) : ℝ) / 20 ≤ 4 / 5) ∧ (4 / 5 : ℝ) < ((min 17 20 : ℕ) : ℝ) / 20 ∧
    (∀ t : ℕ, ((min t 20 : ℕ) : ℝ) / 20 ≤ 1) ∧ ((min 20 20 : ℕ) : ℝ) / 20 = 1 ∧
    (∀ t : ℕ, t < 18 → ((min t 21 : ℕ) : ℝ) / 20 ≤ 17 / 20) ∧ (17 / 20 : ℝ) < ((min 18 21 : ℕ) : ℝ) / 20 ∧
    ((min 21 21 : ℕ) : ℝ) / 20 = 21 / 20 := by
  refine ⟨by norm_num, by norm_num, fun t => ?_, fun t ht => ?_, fun t ht => ?_, ?_, fun t => ?_, ?_,
    fun t ht => ?_, ?_, ?_⟩
  · have h : ((min (t + 1) 20 : ℕ) : ℝ) ≤ ((min t 20 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show min (t + 1) 20 ≤ min t 20 + 1 by omega)
    linarith
  · have h : ((min (t + 1) 20 : ℕ) : ℝ) ≤ ((min t 20 : ℕ) : ℝ) := by
      exact_mod_cast (show min (t + 1) 20 ≤ min t 20 by omega)
    linarith
  · have h : ((min t 20 : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (show min t 20 ≤ 16 by omega)
    linarith
  · rw [show min 17 20 = 17 by omega]
    norm_num
  · have h : ((min t 20 : ℕ) : ℝ) ≤ 20 := by exact_mod_cast (show min t 20 ≤ 20 by omega)
    linarith
  · rw [show min 20 20 = 20 by omega]
    norm_num
  · have h : ((min t 21 : ℕ) : ℝ) ≤ 17 := by exact_mod_cast (show min t 21 ≤ 17 by omega)
    linarith
  · rw [show min 18 21 = 18 by omega]
    norm_num
  · rw [show min 21 21 = 21 by omega]
    norm_num

end Veil.Stock
