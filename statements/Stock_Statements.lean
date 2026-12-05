/-
veil: harm that builds slowly, a stock with recovery and a gate that tracks an upper stock (Section 11).
STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Stock.lean` repeats every definition and statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
The model (Proposition 11.1): a stock `S : ℕ → ℝ`, one value for each round, with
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
  sorry

/-- **The upper stock tracks the stock.** With every recovery rate in `[r_lo, 1]`, every potency in `[0, g_hi]`,
nonnegative exposure and `0 ≤ S 0 ≤ U 0`, the upper stock, which uses only the bounds, is at least the stock in every
round. -/
theorem upper_tracks (S U r g e : ℕ → ℝ) (r_lo g_hi : ℝ)
    (hS : ∀ t, S (t + 1) = (1 - r t) * S t + g t * e t)
    (hU : ∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e t)
    (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ g_hi) (he : ∀ t, 0 ≤ e t)
    (hS0 : 0 ≤ S 0) (hU0 : S 0 ≤ U 0) :
    ∀ t, S t ≤ U t := by
  sorry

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
  sorry

/-- **A per-round increment rule suffices from a start at most `sStar`.** If the stock starts in `[0, sStar]`, every
recovery rate is in `[r_lo, 1]` and every round's increment bound passes `g_hi · e t ≤ r_lo · sStar`, the stock is at
most `sStar` in every round. Without the start, it fails (`Veil.StockControls.increments_not_enough`). -/
theorem increments_from_below (S r g e : ℕ → ℝ) (r_lo g_hi sStar : ℝ)
    (hS : ∀ t, S (t + 1) = (1 - r t) * S t + g t * e t)
    (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ g_hi) (he : ∀ t, 0 ≤ e t)
    (hS0 : 0 ≤ S 0) (hstart : S 0 ≤ sStar) (hinc : ∀ t, g_hi * e t ≤ r_lo * sStar) :
    ∀ t, S t ≤ sStar := by
  sorry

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

/-- **The gate, run (Proposition 11.1(a)).** For any nonnegative requests, a stock whose round `t + 1` adds
`g t · gateAdm … t`, what the gate admits, with recovery `r t ∈ [r_lo, 1]`, `0 ≤ r_lo`, potency `g t ∈ [0, g_hi]` and
`0 ≤ S 0 ≤ U0 ≤ sStar`, satisfies `0 ≤ S t ≤ gateU … t ≤ sStar` in every round. -/
theorem gate_run_keeps_below (S r g req : ℕ → ℝ) (r_lo g_hi sStar U0 : ℝ)
    (hS : ∀ t, S (t + 1) = (1 - r t) * S t + g t * gateAdm r_lo g_hi sStar U0 req t)
    (hr0 : 0 ≤ r_lo) (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ g_hi) (hreq : ∀ t, 0 ≤ req t)
    (hS0 : 0 ≤ S 0) (hU0 : S 0 ≤ U0) (hstart : U0 ≤ sStar) :
    ∀ t, 0 ≤ S t ∧ S t ≤ gateU r_lo g_hi sStar U0 req t ∧ gateU r_lo g_hi sStar U0 req t ≤ sStar := by
  sorry

/-! ### Steady exposure -/

/-- **Steady exposure (Proposition 11.1(b)).** Let `0 < r_lo ≤ 1`, `g_hi > 0` and `sStar ≥ 0`. (a) A constant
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
  sorry

/-! ### The alarm -/

/-- **The alarm's margin.** Let the stock rise by at most `v ≥ 0` a round, be below the alarm level `a` at round `0`
and in every round before `τ` (so `τ` may be the first round at or above `a`, and `τ = 0` is allowed), and not rise
from round `τ + d` on (exposure has stopped `d` rounds after the alarm). Then the stock is below `a + v · (d + 1)` in
every round. The constant cannot be lowered (`Veil.StockControls.alarm_margin_tight`). -/
theorem alarm_margin (S : ℕ → ℝ) (v a : ℝ) (τ d : ℕ) (hv : 0 ≤ v)
    (hrise : ∀ t, S (t + 1) ≤ S t + v) (h0 : S 0 < a) (hbefore : ∀ t, t < τ → S t < a)
    (hstop : ∀ t, τ + d ≤ t → S (t + 1) ≤ S t) :
    ∀ t, S t < a + v * ((d : ℝ) + 1) := by
  sorry

/-- **The alarm keeps the stock below `sStar`.** `alarm_margin` with the alarm level `a = sStar − v · (d + 1)`: the
stock is below `sStar` in every round. -/
theorem alarm_keeps_below (S : ℕ → ℝ) (v sStar : ℝ) (τ d : ℕ) (hv : 0 ≤ v)
    (hrise : ∀ t, S (t + 1) ≤ S t + v) (h0 : S 0 < sStar - v * ((d : ℝ) + 1))
    (hbefore : ∀ t, t < τ → S t < sStar - v * ((d : ℝ) + 1))
    (hstop : ∀ t, τ + d ≤ t → S (t + 1) ≤ S t) :
    ∀ t, S t < sStar := by
  sorry

/-- **The alarm's margin, with `≤`.** As `alarm_margin`, with the stock at most `a` (rather than below it) at round
`0` and in every round before `τ`: then it is at most `a + v · (d + 1)` in every round. -/
theorem alarm_margin_le (S : ℕ → ℝ) (v a : ℝ) (τ d : ℕ) (hv : 0 ≤ v)
    (hrise : ∀ t, S (t + 1) ≤ S t + v) (h0 : S 0 ≤ a) (hbefore : ∀ t, t < τ → S t ≤ a)
    (hstop : ∀ t, τ + d ≤ t → S (t + 1) ≤ S t) :
    ∀ t, S t ≤ a + v * ((d : ℝ) + 1) := by
  sorry

/-- **One path under a detector (Proposition 11.1(c), on a path).** Let the stock rise by at most `v ≥ 0` a round and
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
  sorry

/-- **The chance of passing the threshold (Proposition 11.1(c)).** On any measure space of outcomes `ω` (a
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
  sorry

/-- **Exposure stopped with nothing in flight (`R = 0`).** `alarm_chance` with `xa = xStar − v · (ℓ + 1)` and a stock
that does not rise in any round after the alarm. -/
theorem alarm_chance_stopped {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℕ → ℝ) (A : Ω → ℕ∞)
    (v xStar : ℝ) (ℓ : ℕ) (δa : ℝ≥0∞) (hv : 0 ≤ v)
    (hrise : ∀ ω t, X ω (t + 1) ≤ X ω t + v) (h0 : ∀ ω, X ω 0 ≤ xStar - v * ((ℓ : ℝ) + 1))
    (hstop : ∀ ω (t : ℕ), A ω ≤ t → X ω (t + 1) ≤ X ω t)
    (hdet : μ {ω | ∃ t : ℕ, xStar - v * ((ℓ : ℝ) + 1) < X ω t ∧
      (∀ s, s < t → X ω s ≤ xStar - v * ((ℓ : ℝ) + 1)) ∧ ((t + ℓ : ℕ) : ℕ∞) < A ω} ≤ δa) :
    μ {ω | ∃ t, xStar < X ω t} ≤ δa := by
  sorry

/-- **Zero recovery: a lifetime budget that counts the initial stock.** With no certified recovery the upper stock
is `U t = U 0 + g_hi · Σ_{k < t} e k`, and if the gate's condition `U t + g_hi · e t ≤ sStar` holds in every round
from `U 0 ≤ sStar`, the exposure admitted over the whole lifetime is at most `(sStar − U 0) / g_hi`: what remains
after the initial stock, not `sStar / g_hi`. -/
theorem zero_recovery_budget (U e : ℕ → ℝ) (g_hi sStar : ℝ) (hg : 0 < g_hi)
    (hU : ∀ t, U (t + 1) = U t + g_hi * e t) (hstart : U 0 ≤ sStar) (hgate : ∀ t, U t + g_hi * e t ≤ sStar) :
    (∀ t, U t = U 0 + g_hi * ∑ k ∈ Finset.range t, e k) ∧
      ∀ t, ∑ k ∈ Finset.range t, e k ≤ (sStar - U 0) / g_hi := by
  sorry

/-- **The stock model meets the alarm's premises.** With recovery rates in `[0, 1]`, nonnegative potency and
exposure and `S 0 ≥ 0`: a round whose increment `g t · e t` is at most `v` raises the stock by at most `v`, and a round
with no exposure does not raise it. -/
theorem stock_rise (S r g e : ℕ → ℝ) (v : ℝ)
    (hS : ∀ t, S (t + 1) = (1 - r t) * S t + g t * e t)
    (hr : ∀ t, 0 ≤ r t ∧ r t ≤ 1) (hg : ∀ t, 0 ≤ g t) (he : ∀ t, 0 ≤ e t) (hS0 : 0 ≤ S 0) (t : ℕ) :
    (g t * e t ≤ v → S (t + 1) ≤ S t + v) ∧ (e t = 0 → S (t + 1) ≤ S t) := by
  sorry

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
  sorry

/-- **The worked first refusals.** With `sStar = 1`, `g_hi = 1/10`, `r_lo = 1/20` and an empty upper stock, a constant
request `51/100` is admitted in rounds `1` to `76` and first refused in round `77`, and a constant request `3/5` is
admitted in rounds `1` to `34` and first refused in round `35` (examples/stock_gate.out, part 2). The gate's condition
for round `t + 1` is read at `gateU … t`. -/
theorem worked_first_refusals :
    (∀ t, t < 76 → (1 - 1 / 20) * gateU (1 / 20) (1 / 10) 1 0 (fun _ => 51 / 100) t + 1 / 10 * (51 / 100) ≤ (1 : ℝ)) ∧
    (1 : ℝ) < (1 - 1 / 20) * gateU (1 / 20) (1 / 10) 1 0 (fun _ => 51 / 100) 76 + 1 / 10 * (51 / 100) ∧
    (∀ t, t < 34 → (1 - 1 / 20) * gateU (1 / 20) (1 / 10) 1 0 (fun _ => 3 / 5) t + 1 / 10 * (3 / 5) ≤ (1 : ℝ)) ∧
    (1 : ℝ) < (1 - 1 / 20) * gateU (1 / 20) (1 / 10) 1 0 (fun _ => 3 / 5) 34 + 1 / 10 * (3 / 5) := by
  sorry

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
  sorry

/-- **The worked zero-recovery budget.** With `sStar = 1` and `g_hi = 1/10`, an initial upper stock `4/5` leaves a
lifetime exposure of `(1 − 4/5) / (1/10) = 2`, not the `1 / (1/10) = 10` of an empty start; and a gate that admits
`1/2` a round from `4/5` with no recovery keeps the total admitted at most `2` in every round. -/
theorem worked_zero_recovery :
    ((1 : ℝ) - 4 / 5) / (1 / 10) = 2 ∧ (1 : ℝ) / (1 / 10) = 10 ∧
    (∀ (U e : ℕ → ℝ), U 0 = 4 / 5 → (∀ t, U (t + 1) = U t + 1 / 10 * e t) → (∀ t, U t + 1 / 10 * e t ≤ 1) →
      ∀ t, ∑ k ∈ Finset.range t, e k ≤ 2) := by
  sorry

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
  sorry

end Veil.Stock
