/-
veil: stocks of harm, second module (Section 11: Propositions 11.4(a) second sentence, (c) with a reserve, (d) the
Every proof here is `sorry`. The proof file `Veil/Stock2.lean` repeats every definition and statement word for word.
Its helper lemmas are not stated here. This file was made from the proof file by replacing each
proof with `sorry`.
register gate, 11.1, 11.2, 11.5, 11.6, 11.7, 11.11, and the text around them). STATEMENTS, 5 December 2026.
Built on `Veil.Stock` (release 12): its gate (`gateU`, `gateAdm`), its stock model and its alarm theorems are used,
not restated. The register gate of 11.4(d) models effects in flight explicitly (each admission's recorded latest
landing step and its landings), proves the stock below `U + R`, and discharges the premises `Veil.Stock.alarm_chance`
takes on the rise and on what lands after the stop (`alarm_chance_register`).
-/

import Mathlib
import Veil.Stock
import Veil.TopSum

open MeasureTheory
open scoped ENNReal BigOperators

namespace Veil.Stock2

open Veil.Stock

/-! ## Proposition 11.4: zero recovery, the alarm with a reserve, the register gate (d), and the link -/

section Reg

open MeasureTheory
open scoped ENNReal BigOperators
open Veil.Stock

/-! ### Zero recovery, the gate run (Proposition 11.4(a), second sentence) -/

/-- **Zero recovery, the gate run (Proposition 11.4(a)).** The gate of `Veil.Stock` run with no certified recovery
(`r_lo = 0`), from `0 ≤ U0 ≤ sStar`, with potency bound `g_hi > 0` and any nonnegative requests, admits at most
`(sStar − U0) / g_hi` of exposure in all: over every horizon `T`, `g_hi` times the total admitted is at most
`sStar − U0`. -/
theorem zero_recovery_lifetime (g_hi sStar U0 : ℝ) (req : ℕ → ℝ)
    (hg : 0 < g_hi) (hU0 : 0 ≤ U0) (hU0s : U0 ≤ sStar) (hreq : ∀ t, 0 ≤ req t) (T : ℕ) :
    g_hi * (∑ t ∈ Finset.range T, gateAdm 0 g_hi sStar U0 req t) ≤ sStar - U0 := by
  sorry

/-- **The worked zero-recovery run (examples/stock_latent.out, part 4).** With `sStar = 1`, `g_hi = 1/10`, no
recovery and requests of `1/4` every round from an upper stock of `4/5`, the gate admits at most `2` in all over every
horizon, and exactly `2` within the first `8` rounds (from an empty start the budget is `10`). -/
theorem worked_zero_recovery_run :
    (∀ T, ∑ t ∈ Finset.range T, gateAdm 0 (1 / 10) 1 (4 / 5) (fun _ => 1 / 4) t ≤ 2) ∧
    ∑ t ∈ Finset.range 8, gateAdm 0 (1 / 10) 1 (4 / 5) (fun _ => 1 / 4) t = 2 ∧
    ((1 : ℝ) - 0) / (1 / 10) = 10 := by
  sorry

/-! ### After the stop -/

/-- **After the stop.** With nonnegative recovery and a nonnegative stock that, from round `A` on, follows
`S (t + 1) = (1 − r t) · S t + y t` with landings `y t` whose total from `A` is at most `R`, the stock never
exceeds its value at `A` plus `R`. -/
theorem after_stop_le (S r y : ℕ → ℝ) (A : ℕ) (R : ℝ)
    (hr0 : ∀ t, 0 ≤ r t) (hS : ∀ t, 0 ≤ S t)
    (hstep : ∀ t, A ≤ t → S (t + 1) = (1 - r t) * S t + y t)
    (hR : ∀ t, A ≤ t → ∑ k ∈ Finset.Ico A t, y k ≤ R) :
    ∀ t, A ≤ t → S t ≤ S A + R := by
  sorry

/-! ### The alarm with a reserve, rising only while exposure runs (Proposition 11.4(c)) -/

/-- **One path under a detector, with a reserve (Proposition 11.4(c), on a path).** The stock rises by at most
`v ≥ 0` a round while exposure runs (rounds `t` with `t < A`, where the alarm stops exposure at the end of round `A`,
`A = ⊤`: never), and after the stop it rises by at most `R ≥ 0` in all above its value at the stop. With the alarm
level `xStar − v · (ℓ + 1) − R`, a start at most that level, and an alarm that comes by the end of round `τ + ℓ`,
`τ` the first round in which the stock exceeds the alarm level, the stock is at most `xStar` in every round. Nothing
is assumed about the rounds after the stop beyond the reserve. -/
theorem alarm_path_reserve (X : ℕ → ℝ) (A : ℕ∞) (v R xStar : ℝ) (ℓ : ℕ)
    (hv : 0 ≤ v) (hR : 0 ≤ R)
    (hrise : ∀ t : ℕ, (t : ℕ∞) < A → X (t + 1) ≤ X t + v)
    (hafter : ∀ n : ℕ, A = n → ∀ s, n ≤ s → X s ≤ X n + R)
    (h0 : X 0 ≤ xStar - v * ((ℓ : ℝ) + 1) - R)
    (hintime : ∀ τ : ℕ, xStar - v * ((ℓ : ℝ) + 1) - R < X τ →
        (∀ s, s < τ → X s ≤ xStar - v * ((ℓ : ℝ) + 1) - R) → A ≤ ((τ + ℓ : ℕ) : ℕ∞)) :
    ∀ t, X t ≤ xStar := by
  sorry

/-- **The chance of passing the threshold, with a reserve (Proposition 11.4(c)).** On any measure space of
outcomes, let every path rise by at most `v ≥ 0` a round while exposure runs, rise by at most `R ≥ 0` in all after
its alarm stops exposure, and start at most `xa = xStar − v · (ℓ + 1) − R`. If the outcomes on which the alarm comes
late (the stock first exceeds `xa` in some round `τ` and the alarm is not raised by the end of round `τ + ℓ`) have
measure at most `δa`, the outcomes on which the stock ever exceeds `xStar` have measure at most `δa`. No bound on
recovery is used, no horizon and no measurability. -/
theorem alarm_chance_reserve {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℕ → ℝ) (A : Ω → ℕ∞) (v R xStar : ℝ) (ℓ : ℕ) (δa : ℝ≥0∞) (hv : 0 ≤ v) (hR : 0 ≤ R)
    (hrise : ∀ ω (t : ℕ), (t : ℕ∞) < A ω → X ω (t + 1) ≤ X ω t + v)
    (hafter : ∀ ω (n : ℕ), A ω = n → ∀ s, n ≤ s → X ω s ≤ X ω n + R)
    (h0 : ∀ ω, X ω 0 ≤ xStar - v * ((ℓ : ℝ) + 1) - R)
    (hlate : μ {ω | ∃ τ : ℕ, xStar - v * ((ℓ : ℝ) + 1) - R < X ω τ ∧
        (∀ s, s < τ → X ω s ≤ xStar - v * ((ℓ : ℝ) + 1) - R) ∧ ((τ + ℓ : ℕ) : ℕ∞) < A ω} ≤ δa) :
    μ {ω | ∃ t, xStar < X ω t} ≤ δa := by
  sorry

/-! ### The register gate (Proposition 11.4(d)): effects that land later

Rounds as in `Veil.Stock`: the step from `t` to `t + 1` admits `e t`. The exposure admitted in step `s` carries a
recorded latest landing step `s + Δ s`; what of it lands in step `j` (adds to the stock at `j + 1`) is `L s j ≥ 0`,
zero outside the steps `s … s + Δ s`, and the amounts sum to at most `g_hi · e s`. -/

/-- **The register's reserve `R t`**: `g_hi` times the exposure admitted before round `t` whose latest landing step
is `t` or later (its increment is counted whole, undecayed, until then). -/
noncomputable def regR (g_hi : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) : ℝ :=
  g_hi * ∑ s ∈ Finset.range t, if t ≤ s + Δ s then e s else 0

/-- **The register's decayed part `U t`**: from `U0`, decays at `r_lo` and takes in `g_hi · e s` at the step
`s + Δ s`, the latest step in which round `s`'s increment can land. -/
noncomputable def regU (r_lo g_hi U0 : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) : ℕ → ℝ
  | 0 => U0
  | t + 1 => (1 - r_lo) * regU r_lo g_hi U0 e Δ t
      + g_hi * ∑ s ∈ Finset.range (t + 1), if s + Δ s = t then e s else 0

/-- (helper) What has landed by round `t` of the admissions still outstanding at `t`. -/
noncomputable def regLanded (L : ℕ → ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) : ℝ :=
  ∑ s ∈ Finset.range t, if t ≤ s + Δ s then ∑ j ∈ Finset.range t, L s j else 0

/-- **Conservation of the register (Proposition 11.4(d)).** Moving an increment from `R` to `U` when its latest
step comes changes nothing: `U (t+1) + R (t+1) = (1 − r_lo) · U t + R t + g_hi · e t`. -/
theorem register_step (r_lo g_hi U0 : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) :
    regU r_lo g_hi U0 e Δ (t + 1) + regR g_hi e Δ (t + 1)
      = (1 - r_lo) * regU r_lo g_hi U0 e Δ t + regR g_hi e Δ t + g_hi * e t := by
  sorry

/-- **The register does not rise in a round that admits nothing (Proposition 11.4(d)).** -/
theorem register_noninc (r_lo g_hi U0 : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ)
    (hr : 0 ≤ r_lo) (hU : 0 ≤ regU r_lo g_hi U0 e Δ t) (he : e t = 0) :
    regU r_lo g_hi U0 e Δ (t + 1) + regR g_hi e Δ (t + 1)
      ≤ regU r_lo g_hi U0 e Δ t + regR g_hi e Δ t := by
  sorry

/-- **The register bounds the stock (Proposition 11.4(d)).** Let round `s` admit `e s ≥ 0` with recorded latest
landing step `s + Δ s`, let what of it lands in step `t` be `L s t ≥ 0`, zero outside the steps `s … s + Δ s`, the
amounts summing to at most `g_hi · e s`, and let the stock follow `S (t + 1) = (1 − r t) · S t + y t` with
`y t = Σ_{s ≤ t} L s t`, recovery `r t ∈ [r_lo, 1]`, `0 ≤ r_lo`, and `0 ≤ S 0 ≤ U0`. (The admitted `e s` need no
sign premise here: the landings are nonnegative and bounded by `g_hi · e s`.) Then in every round
`0 ≤ S t ≤ U t + R t`, with `U` and `R` the register's two parts. No bound on the true potency beyond the landings'
total is used. -/
theorem register_tracks (S r y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (r_lo g_hi U0 : ℝ)
    (hr_lo : 0 ≤ r_lo) (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1)
    (hS0 : 0 ≤ S 0) (hSU : S 0 ≤ U0)
    (hL0 : ∀ s t, 0 ≤ L s t) (hLwin : ∀ s t, (t < s ∨ s + Δ s < t) → L s t = 0)
    (hLsum : ∀ s, ∑ t ∈ Finset.Icc s (s + Δ s), L s t ≤ g_hi * e s)
    (hy : ∀ t, y t = ∑ s ∈ Finset.range (t + 1), L s t)
    (hstep : ∀ t, S (t + 1) = (1 - r t) * S t + y t) :
    ∀ t, 0 ≤ S t ∧ S t ≤ regU r_lo g_hi U0 e Δ t + regR g_hi e Δ t := by
  sorry

/-- **The register gate keeps the stock below its threshold (Proposition 11.4(d)).** In the model of
`register_tracks`, with `0 ≤ U0 ≤ sStar` and `g_hi ≥ 0`, let the gate admit a round's exposure only if the register
then stays at most `sStar`: whenever `e t > 0`, `U (t+1) + R (t+1) ≤ sStar`. Then in every round
`0 ≤ S t ≤ U t + R t ≤ sStar`. -/
theorem register_keeps_below (S r y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (r_lo g_hi sStar U0 : ℝ)
    (hr_lo : 0 ≤ r_lo) (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1) (hg : 0 ≤ g_hi) (he : ∀ s, 0 ≤ e s)
    (hS0 : 0 ≤ S 0) (hSU : S 0 ≤ U0) (hU0 : U0 ≤ sStar)
    (hL0 : ∀ s t, 0 ≤ L s t) (hLwin : ∀ s t, (t < s ∨ s + Δ s < t) → L s t = 0)
    (hLsum : ∀ s, ∑ t ∈ Finset.Icc s (s + Δ s), L s t ≤ g_hi * e s)
    (hy : ∀ t, y t = ∑ s ∈ Finset.range (t + 1), L s t)
    (hstep : ∀ t, S (t + 1) = (1 - r t) * S t + y t)
    (hgate : ∀ t, 0 < e t → regU r_lo g_hi U0 e Δ (t + 1) + regR g_hi e Δ (t + 1) ≤ sStar) :
    ∀ t, 0 ≤ S t ∧ S t ≤ regU r_lo g_hi U0 e Δ t + regR g_hi e Δ t ∧
      regU r_lo g_hi U0 e Δ t + regR g_hi e Δ t ≤ sStar := by
  sorry

/-- (helper) The register gate run up to round `n`: the admissions of the rounds before `n`, zero after. -/
noncomputable def regAdmUpTo (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) (Δ : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 0
  | n + 1 => Function.update (regAdmUpTo r_lo g_hi sStar U0 req Δ n) n
      (if (1 - r_lo) * regU r_lo g_hi U0 (regAdmUpTo r_lo g_hi sStar U0 req Δ n) Δ n
          + regR g_hi (regAdmUpTo r_lo g_hi sStar U0 req Δ n) Δ n + g_hi * req n ≤ sStar then req n else 0)

/-- **The register gate, run.** Round `t` requests `req t` with recorded latest landing step `t + Δ t`; the gate
admits the request in full if the register with it, `(1 − r_lo) · U t + R t + g_hi · req t`, is at most `sStar`, and
nothing otherwise. -/
noncomputable def regAdm (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) (Δ : ℕ → ℕ) (t : ℕ) : ℝ :=
  regAdmUpTo r_lo g_hi sStar U0 req Δ (t + 1) t

/-- **The register gate, run, keeps the stock below its threshold (Proposition 11.4(d)).** For any nonnegative
requests with recorded latest landing steps, the stock built from what the register gate admits, landing in any split
over each admission's window and summing to at most `g_hi` times it, with recovery in `[r_lo, 1]`, `0 ≤ r_lo`,
`g_hi ≥ 0` and `0 ≤ S 0 ≤ U0 ≤ sStar`, satisfies `0 ≤ S t ≤ U t + R t ≤ sStar` in every round. -/
theorem register_run_keeps_below (S r y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (req : ℕ → ℝ) (Δ : ℕ → ℕ)
    (r_lo g_hi sStar U0 : ℝ)
    (hr_lo : 0 ≤ r_lo) (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1) (hg : 0 ≤ g_hi) (hreq : ∀ t, 0 ≤ req t)
    (hS0 : 0 ≤ S 0) (hSU : S 0 ≤ U0) (hU0 : U0 ≤ sStar)
    (hL0 : ∀ s t, 0 ≤ L s t) (hLwin : ∀ s t, (t < s ∨ s + Δ s < t) → L s t = 0)
    (hLsum : ∀ s, ∑ t ∈ Finset.Icc s (s + Δ s), L s t ≤ g_hi * regAdm r_lo g_hi sStar U0 req Δ s)
    (hy : ∀ t, y t = ∑ s ∈ Finset.range (t + 1), L s t)
    (hstep : ∀ t, S (t + 1) = (1 - r t) * S t + y t) :
    ∀ t, 0 ≤ S t ∧ S t ≤ regU r_lo g_hi U0 (regAdm r_lo g_hi sStar U0 req Δ) Δ t
        + regR g_hi (regAdm r_lo g_hi sStar U0 req Δ) Δ t ∧
      regU r_lo g_hi U0 (regAdm r_lo g_hi sStar U0 req Δ) Δ t
        + regR g_hi (regAdm r_lo g_hi sStar U0 req Δ) Δ t ≤ sStar := by
  sorry

/-- **With no delays the register is the gate of Proposition 11.4(a).** With every `Δ s = 0` the reserve is `0` and
the decayed part follows the upper-stock recursion `U (t+1) = (1 − r_lo) · U t + g_hi · e t` of `Veil.Stock`. -/
theorem register_reduces (r_lo g_hi U0 : ℝ) (e : ℕ → ℝ) :
    ∀ t, regR g_hi e (fun _ => 0) t = 0 ∧
      regU r_lo g_hi U0 e (fun _ => 0) (t + 1) = (1 - r_lo) * regU r_lo g_hi U0 e (fun _ => 0) t + g_hi * e t := by
  sorry

/-- **The register gate run reduces to the gate of `Veil.Stock` with no delays.** With every `Δ s = 0` the register
gate run admits in round `t + 1` exactly what `Veil.Stock.gateAdm` admits in round `t + 1`, and its decayed part is
`Veil.Stock.gateU` (requests shifted to `Veil.Stock`'s numbering, which asks `req (t + 1)` in round `t + 1`). -/
theorem register_run_reduces (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) :
    ∀ t, regU r_lo g_hi U0 (regAdm r_lo g_hi sStar U0 (fun s => req (s + 1)) (fun _ => 0)) (fun _ => 0) t
        = gateU r_lo g_hi sStar U0 req t ∧
      regAdm r_lo g_hi sStar U0 (fun s => req (s + 1)) (fun _ => 0) t = gateAdm r_lo g_hi sStar U0 req t := by
  sorry

/-- **A restart or transfer from the register's record (Proposition 11.4(d) and the text after it).** From round `T`
on, the register's two parts depend only on `U T`, on the records still outstanding at `T` (admissions `s < T` with
`T ≤ s + Δ s`: the increment and the latest step) and on the admissions from `T` on. So a holder that takes over at
`T` with that record computes the same register, and the same gate, in every later round. -/
theorem register_restart (r_lo g_hi U0 U0' : ℝ) (e e' : ℕ → ℝ) (Δ Δ' : ℕ → ℕ) (T : ℕ)
    (hU : regU r_lo g_hi U0 e Δ T = regU r_lo g_hi U0' e' Δ' T)
    (hout : ∀ s, s < T → (T ≤ s + Δ s ↔ T ≤ s + Δ' s))
    (hrec : ∀ s, s < T → T ≤ s + Δ s → e s = e' s ∧ Δ s = Δ' s)
    (hlater : ∀ s, T ≤ s → e s = e' s ∧ Δ s = Δ' s) :
    ∀ t, T ≤ t → regU r_lo g_hi U0 e Δ t = regU r_lo g_hi U0' e' Δ' t ∧
      regR g_hi e Δ t = regR g_hi e' Δ' t := by
  sorry

/-! ### The link to the alarm: the reserve read from the register (Proposition 11.4(c) with (d)) -/

/-- **After the alarm the stock rises by at most the register's reserve (Proposition 11.4(c), discharged by (d)).**
In the model of `register_tracks` with recovery only in `[0, 1]`, if no exposure is admitted from step `n` on (the
alarm stops exposure at the end of round `n`), then in every round `m ≥ n` the stock is at most its value at `n` plus
the register's reserve `R n`: the premise `X s ≤ X n + R` of `Veil.Stock.alarm_path` holds with `R = R n`. -/
theorem register_after_stop (S r y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (g_hi : ℝ) (n : ℕ)
    (hr : ∀ t, 0 ≤ r t ∧ r t ≤ 1) (hS0 : 0 ≤ S 0)
    (hL0 : ∀ s t, 0 ≤ L s t) (hLwin : ∀ s t, (t < s ∨ s + Δ s < t) → L s t = 0)
    (hLsum : ∀ s, ∑ t ∈ Finset.Icc s (s + Δ s), L s t ≤ g_hi * e s)
    (hy : ∀ t, y t = ∑ s ∈ Finset.range (t + 1), L s t)
    (hstep : ∀ t, S (t + 1) = (1 - r t) * S t + y t)
    (hstop : ∀ s, n ≤ s → e s = 0) :
    ∀ m, n ≤ m → S m ≤ S n + regR g_hi e Δ n := by
  sorry

/-- **The register's reserve with bounded delays and admissions.** If no recorded delay exceeds `D` and no round
admits more than `ebar`, the reserve is at most `g_hi · ebar · D` in every round: the `R = ν̄ ē Δ` of the text. -/
theorem regR_le (g_hi ebar : ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (D : ℕ) (hg : 0 ≤ g_hi) (he : ∀ s, 0 ≤ e s)
    (hebar : ∀ s, e s ≤ ebar) (hΔ : ∀ s, Δ s ≤ D) (t : ℕ) :
    regR g_hi e Δ t ≤ g_hi * ebar * D := by
  sorry

/-- **One round's rise with bounded delays and admissions.** In the model of `register_tracks`, if no recorded delay
exceeds `D`, no round admits more than `ebar`, and recovery is in `[0, 1]`, the stock rises by at most
`g_hi · ebar · (D + 1)` in any round: the `v = ν̄ ē (Δ + 1)` of the text. -/
theorem register_rise_le (S r y : ℕ → ℝ) (L : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (Δ : ℕ → ℕ) (g_hi ebar : ℝ) (D : ℕ)
    (hr : ∀ t, 0 ≤ r t ∧ r t ≤ 1) (hS0 : 0 ≤ S 0) (hg : 0 ≤ g_hi) (he : ∀ s, 0 ≤ e s)
    (hebar : ∀ s, e s ≤ ebar) (hΔ : ∀ s, Δ s ≤ D)
    (hL0 : ∀ s t, 0 ≤ L s t) (hLwin : ∀ s t, (t < s ∨ s + Δ s < t) → L s t = 0)
    (hLsum : ∀ s, ∑ t ∈ Finset.Icc s (s + Δ s), L s t ≤ g_hi * e s)
    (hy : ∀ t, y t = ∑ s ∈ Finset.range (t + 1), L s t)
    (hstep : ∀ t, S (t + 1) = (1 - r t) * S t + y t) (t : ℕ) :
    S (t + 1) ≤ S t + g_hi * ebar * ((D : ℝ) + 1) := by
  sorry

/-- **The alarm with its reserve read from the register (Proposition 11.4(c) and (d) together).** On any measure
space of outcomes, let each outcome's stock follow the register model of `register_tracks` (recovery only in
`[0, 1]`, landings within each admission's recorded window and summing to at most `g_hi` times it), with no recorded
delay above `D` and no round admitting more than `ebar`, and let the alarm stop all exposure from the end of its
round `A ω` (`⊤`: never). With `v = g_hi · ebar · (D + 1)` and `R = g_hi · ebar · D` the premises of
`Veil.Stock.alarm_chance` on the rise and on what lands after the stop are then theorems, not assumptions: if the
stock starts at most `xa`, `xa + v · (ℓ + 1) + R ≤ xStar`, and the outcomes on which the alarm comes late have
measure at most `δa`, then the outcomes on which the stock ever exceeds `xStar` have measure at most `δa`. -/
theorem alarm_chance_register {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S r y : Ω → ℕ → ℝ) (L : Ω → ℕ → ℕ → ℝ) (e : Ω → ℕ → ℝ) (Δ : Ω → ℕ → ℕ) (A : Ω → ℕ∞)
    (g_hi ebar xa xStar : ℝ) (D ℓ : ℕ) (δa : ℝ≥0∞) (hg : 0 ≤ g_hi) (hebar0 : 0 ≤ ebar)
    (hr : ∀ ω t, 0 ≤ r ω t ∧ r ω t ≤ 1) (he : ∀ ω s, 0 ≤ e ω s) (hebar : ∀ ω s, e ω s ≤ ebar)
    (hΔ : ∀ ω s, Δ ω s ≤ D) (hS0 : ∀ ω, 0 ≤ S ω 0)
    (hL0 : ∀ ω s t, 0 ≤ L ω s t) (hLwin : ∀ ω s t, (t < s ∨ s + Δ ω s < t) → L ω s t = 0)
    (hLsum : ∀ ω s, ∑ t ∈ Finset.Icc s (s + Δ ω s), L ω s t ≤ g_hi * e ω s)
    (hy : ∀ ω t, y ω t = ∑ s ∈ Finset.range (t + 1), L ω s t)
    (hstep : ∀ ω t, S ω (t + 1) = (1 - r ω t) * S ω t + y ω t)
    (hstop : ∀ ω (s : ℕ), A ω ≤ s → e ω s = 0)
    (hmargin : xa + g_hi * ebar * ((D : ℝ) + 1) * ((ℓ : ℝ) + 1) + g_hi * ebar * D ≤ xStar)
    (h0 : ∀ ω, S ω 0 ≤ xa)
    (hdet : μ {ω | ∃ t : ℕ, xa < S ω t ∧ (∀ s, s < t → S ω s ≤ xa) ∧ ((t + ℓ : ℕ) : ℕ∞) < A ω} ≤ δa) :
    μ {ω | ∃ t, xStar < S ω t} ≤ δa := by
  sorry

end Reg

/-! ## Proposition 11.4, text: the leaky bucket and Lorden's delay; Proposition 11.7, the room shared -/

section Misc

open MeasureTheory
open scoped ENNReal BigOperators
open Veil.Stock

/-! ### The gate as a leaky bucket, and Lorden's delay (the text after Proposition 11.4) -/

/-- **Every flow the gate admits fits a leaky bucket (Proposition 11.4(a), the text after it).** If an upper stock
`xbar` follows `xbar (t + 1) = (1 − ρ) · xbar t + ν · adm t` with `0 ≤ ρ ≤ 1`, `ν > 0`, a nonnegative start and
nonnegative admissions, and stays at most `x` in every round, then over any rounds `s … t − 1`
`ν · Σ adm ≤ x + ρ · x · (t − s)`: the arrival curve of a leaky bucket of size `x / ν` and rate `ρ · x / ν`. -/
theorem gate_arrival_curve (ρ ν x : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hν : 0 < ν)
    (xbar adm : ℕ → ℝ) (h0 : 0 ≤ xbar 0) (hadm : ∀ k, 0 ≤ adm k) (hx : ∀ t, xbar t ≤ x)
    (hstep : ∀ t, xbar (t + 1) = (1 - ρ) * xbar t + ν * adm t) (s t : ℕ) (hst : s ≤ t) :
    ν * ∑ k ∈ Finset.Ico s t, adm k ≤ x + ρ * x * ((t : ℝ) - s) := by
  sorry

/-- **The gate of `Veil.Stock`, run, fits the leaky bucket.** For the gate run with `0 ≤ r_lo ≤ 1`, `g_hi > 0`,
nonnegative requests and `0 ≤ U0 ≤ sStar`, the exposure it admits over rounds `s + 1 … t` satisfies
`g_hi · Σ ≤ sStar + r_lo · sStar · (t − s)`. -/
theorem gate_run_arrival_curve (r_lo g_hi sStar U0 : ℝ) (req : ℕ → ℝ) (h0 : 0 ≤ r_lo) (h1 : r_lo ≤ 1)
    (hg : 0 < g_hi) (hreq : ∀ t, 0 ≤ req t) (hU0 : 0 ≤ U0) (hU0s : U0 ≤ sStar) (s t : ℕ) (hst : s ≤ t) :
    g_hi * ∑ k ∈ Finset.Ico s t, gateAdm r_lo g_hi sStar U0 req k ≤ sStar + r_lo * sStar * ((t : ℝ) - s) := by
  sorry

/-- **Lorden's delay gives the premise of Proposition 11.4(c) (Markov's inequality).** For an alarm round `N`
(measurable) and a change in round `τ`, if `E[(N − τ + 1)⁺] ≤ A` under a law `μ` (the law given the history before
the change, in Lorden's model), the chance that the alarm comes after round `τ + ℓ` is at most `A / (ℓ + 2)`, since
`(N − τ + 1)⁺ ≥ ℓ + 2` exactly then. The expectation is a lower Lebesgue integral, so no integrability is assumed. -/
theorem lorden_delay_markov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : Ω → ℕ) (hN : Measurable N)
    (τ ℓ : ℕ) (A : ℝ)
    (hA : ∫⁻ ω, ENNReal.ofReal (max ((N ω : ℝ) - τ + 1) 0) ∂μ ≤ ENNReal.ofReal A) :
    μ {ω | τ + ℓ < N ω} ≤ ENNReal.ofReal (A / ((ℓ : ℝ) + 2)) := by
  sorry

/-! ### A stock's room shared by a common cap (Proposition 11.7) -/

/-- **The room keeps the upper stock below the threshold (Proposition 11.7(a)).** If each round admits a total
`e t` with `0 ≤ e t` and `g_hi · e t ≤ sStar − (1 − r_lo) · U t` (at most the round's room `E t`), the upper stock
`U (t+1) = (1 − r_lo) · U t + g_hi · e t` stays at most `sStar` from `U 0 ≤ sStar`; and a stock with recovery in
`[r_lo, 1]`, potency in `[0, g_hi]` and `0 ≤ S 0 ≤ U 0` satisfies `0 ≤ S t ≤ U t ≤ sStar` in every round. -/
theorem shared_keeps_below (S U r g e : ℕ → ℝ) (r_lo g_hi sStar : ℝ)
    (hS : ∀ t, S (t + 1) = (1 - r t) * S t + g t * e t)
    (hU : ∀ t, U (t + 1) = (1 - r_lo) * U t + g_hi * e t)
    (hr : ∀ t, r_lo ≤ r t ∧ r t ≤ 1) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ g_hi) (he : ∀ t, 0 ≤ e t)
    (hroom : ∀ t, g_hi * e t ≤ sStar - (1 - r_lo) * U t)
    (hS0 : 0 ≤ S 0) (hSU : S 0 ≤ U 0) (hU0 : U 0 ≤ sStar) :
    ∀ t, 0 ≤ S t ∧ S t ≤ U t ∧ U t ≤ sStar := by
  sorry

/-- **The room is at least the steady rate (Proposition 11.7(b), first part).** With `r_lo ≤ 1`, `g_hi > 0` and an
upper stock at most `sStar`, the round's room `(sStar − (1 − r_lo) · U) / g_hi` is at least `r_lo · sStar / g_hi`. -/
theorem room_ge (r_lo g_hi sStar U : ℝ) (hr1 : r_lo ≤ 1) (hg : 0 < g_hi) (hU : U ≤ sStar) :
    r_lo * sStar / g_hi ≤ (sStar - (1 - r_lo) * U) / g_hi := by
  sorry

/-- **The common level of the room (Proposition 11.7).** For demands `D p ≥ 0` and a room `E ≥ 0`, `θ` is the
common level when either it is the largest level at which `Σ_p min (D p) θ ≤ E`, or every demand fits
(`Σ_p D p ≤ E`) and `θ` is at least every demand. -/
def IsRoomLevel {ι : Type*} [Fintype ι] (D : ι → ℝ) (E θ : ℝ) : Prop :=
  (∑ p, min (D p) θ ≤ E ∧ ∀ θ', ∑ p, min (D p) θ' ≤ E → θ' ≤ θ) ∨ (∑ p, D p ≤ E ∧ ∀ p, D p ≤ θ)

/-- **The common level exists (Proposition 11.7).** For nonnegative demands and a nonnegative room there is a level
`θ` as `IsRoomLevel` asks, and what it admits fits the room. -/
theorem room_level_exists {ι : Type*} [Fintype ι] [Nonempty ι] (D : ι → ℝ) (E : ℝ) (hD : ∀ p, 0 ≤ D p)
    (hE : 0 ≤ E) : ∃ θ, IsRoomLevel D E θ ∧ ∑ p, min (D p) θ ≤ E := by
  sorry

/-- **Each party's floor (Proposition 11.7(b)).** At the common level, each of `n ≥ 1` parties with nonnegative
demands is admitted at least `min (D p) (E / n)` (no sign premise is needed), whatever the others state. -/
theorem room_floor {ι : Type*} [Fintype ι] [Nonempty ι] (D : ι → ℝ) (E θ : ℝ)
    (hθ : IsRoomLevel D E θ) (p : ι) :
    min (D p) (E / Fintype.card ι) ≤ min (D p) θ := by
  sorry

/-- **The shared gate's floor in every round (Proposition 11.7(b)).** With `g_hi > 0`, an upper stock at
most `sStar`, `r_lo ≤ 1`, and the room `E = (sStar − (1 − r_lo) · U) / g_hi` shared at a common level, each of `n` parties with a
nonnegative demand receives at least `min (D p) (r_lo · sStar / (g_hi · n))`. -/
theorem shared_floor {ι : Type*} [Fintype ι] [Nonempty ι] (D : ι → ℝ) (r_lo g_hi sStar U θ : ℝ)
    (hr1 : r_lo ≤ 1) (hg : 0 < g_hi) (hU : U ≤ sStar)
    (hθ : IsRoomLevel D ((sStar - (1 - r_lo) * U) / g_hi) θ) (p : ι) :
    min (D p) (r_lo * sStar / (g_hi * Fintype.card ι)) ≤ min (D p) θ := by
  sorry

/-- **Lowering exposures keeps the plan's charge (Proposition 11.7(c)).** With `c ≥ 0` and `u p ≥ 0`, the charge
`c · Top_m(e) + Σ_p u p · e p` does not rise when every exposure is lowered; so giving each party the lesser of its
cap from the round's plan and its share of the room keeps the plan's charge within its allotment. -/
theorem charge_mono {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (c a : ℝ) (u e e' : ι → ℝ) (hc : 0 ≤ c) (hu : ∀ p, 0 ≤ u p)
    (h : ∀ p, e' p ≤ e p) (hplan : c * Veil.topSum m e + ∑ p, u p * e p ≤ a) :
    c * Veil.topSum m e' + ∑ p, u p * e' p ≤ a := by
  sorry

/-- **The worked shared room (examples/stock_shares.out).** `sStar = 1`, `g_hi = 1/10`, `r_lo = 1/20`; ten parties
state `1/25` and one states `x*/ν̄ + 1/100 = 1001/100`. From an empty upper stock the room is `10` and the common level
is `48/5` (the stating party gets `9.6`, the ten their full `1/25`); the upper stock then reaches `1`, the room is
`1/2` and the level `1/10` (the stating party gets `0.1`, the ten in full), and the upper stock stays `1`. Each of
the eleven is owed at least `r_lo · sStar / (g_hi · 11) = 1/22 ≈ 0.045`. -/
theorem worked_shared :
    let D : Fin 11 → ℝ := fun p => if (p : ℕ) < 10 then 1 / 25 else 1001 / 100
    IsRoomLevel D ((1 - (1 - 1 / 20) * 0) / (1 / 10)) (48 / 5) ∧
    (1 - 1 / 20) * 0 + 1 / 10 * ∑ p, min (D p) (48 / 5) = (1 : ℝ) ∧
    IsRoomLevel D ((1 - (1 - 1 / 20) * 1) / (1 / 10)) (1 / 10) ∧
    (1 - 1 / 20) * 1 + 1 / 10 * ∑ p, min (D p) (1 / 10) = (1 : ℝ) ∧
    (1 / 20 : ℝ) * 1 / (1 / 10 * 11) = 1 / 22 := by
  sorry

end Misc

/-! ## Proposition 11.5: stocks that feed each other -/

section Coupled

open scoped BigOperators
open Filter Topology Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weights of Proposition 11.5: the column sums of `N`, `w' = 1'N`. -/
def coupledW (N : Matrix ι ι ℝ) : ι → ℝ := fun j => ∑ i, N i j

/-- **The weights (Proposition 11.5(a), first claim).** If `N (1 − Abar) = 1` with `N` and `Abar` nonnegative, the
weights `w' = 1'N` are at least `1`, and `w' Abar = w' − 1'`; so for every `ρ` with `ρ · w j ≤ 1` for all `j` (as
`ρ = 1 / max_i w_i` is), `w' Abar ≤ (1 − ρ) w'`. -/
theorem coupled_weights (N Abar : Matrix ι ι ℝ) (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j)
    (hinv : N * (1 - Abar) = 1) (ρ : ℝ) (hρw : ∀ j, ρ * coupledW N j ≤ 1) :
    (∀ j, 1 ≤ coupledW N j) ∧ (∀ j, ∑ i, coupledW N i * Abar i j = coupledW N j - 1) ∧
    (∀ j, ∑ i, coupledW N i * Abar i j ≤ (1 - ρ) * coupledW N j) := by
  sorry

/-- **Every stock below its threshold (Proposition 11.5(a)).** Let `N (1 − Abar) = 1` with `N, Abar ≥ 0`,
`w' = 1'N`, `0 ≤ ρ` with `ρ · w j ≤ 1` (e.g. `ρ = 1 / max_i w_i`), and `ystar ≤ w i · xstar i` for every `i` (e.g.
`ystar = min_i w_i x*_i`). Let the stocks follow `X (t + 1) i = Σ_j A t i j X t j + e t · b t i` with
`0 ≤ A t ≤ Abar`, `0 ≤ b t ≤ bbar`, `e t ≥ 0`, `X 0 ≥ 0`, and let the gate keep
`ȳ (t + 1) = (1 − ρ) ȳ t + (w' bbar) e t` from `w' X 0 ≤ ȳ 0 ≤ ystar`, admitting a positive exposure only if
`ȳ (t + 1) ≤ ystar`. Then on every path, in every round and for every stock,
`0 ≤ X t i ≤ w' X t / w i ≤ ȳ t / w i ≤ xstar i`, and `ȳ t ≤ ystar`. -/
theorem coupled_path [Nonempty ι] (A : ℕ → Matrix ι ι ℝ) (Abar N : Matrix ι ι ℝ) (b : ℕ → ι → ℝ)
    (bbar : ι → ℝ) (e : ℕ → ℝ) (X : ℕ → ι → ℝ) (ybar : ℕ → ℝ) (ρ ystar : ℝ) (xstar : ι → ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 ≤ ρ) (hρw : ∀ j, ρ * coupledW N j ≤ 1)
    (hA : ∀ t i j, 0 ≤ A t i j ∧ A t i j ≤ Abar i j) (hb : ∀ t i, 0 ≤ b t i ∧ b t i ≤ bbar i)
    (he : ∀ t, 0 ≤ e t) (hX0 : ∀ i, 0 ≤ X 0 i)
    (hX : ∀ t i, X (t + 1) i = ∑ j, A t i j * X t j + e t * b t i)
    (hy : ∀ t, ybar (t + 1) = (1 - ρ) * ybar t + (∑ i, coupledW N i * bbar i) * e t)
    (hy0 : ∑ i, coupledW N i * X 0 i ≤ ybar 0) (hstart : ybar 0 ≤ ystar)
    (hgate : ∀ t, 0 < e t → ybar (t + 1) ≤ ystar) (hys : ∀ i, ystar ≤ coupledW N i * xstar i) :
    ∀ t, ybar t ≤ ystar ∧ ∀ i, 0 ≤ X t i ∧ X t i ≤ (∑ j, coupledW N j * X t j) / coupledW N i ∧
      (∑ j, coupledW N j * X t j) / coupledW N i ≤ ybar t / coupledW N i ∧
      ybar t / coupledW N i ≤ xstar i := by
  sorry

/-- The scalar gate on the weighted stock: from `y0`, round `t` (from `t` to `t + 1`) admits the request `req t`
when `(1 − ρ) ȳ + k · req t ≤ ystar`, and nothing otherwise; `coupledGateY` is the gate's `ȳ`. -/
noncomputable def coupledGateY (ρ k ystar y0 : ℝ) (req : ℕ → ℝ) : ℕ → ℝ
  | 0 => y0
  | t + 1 =>
    if (1 - ρ) * coupledGateY ρ k ystar y0 req t + k * req t ≤ ystar then
      (1 - ρ) * coupledGateY ρ k ystar y0 req t + k * req t
    else (1 - ρ) * coupledGateY ρ k ystar y0 req t

/-- What the gate on the weighted stock admits in round `t`. -/
noncomputable def coupledGateAdm (ρ k ystar y0 : ℝ) (req : ℕ → ℝ) (t : ℕ) : ℝ :=
  if (1 - ρ) * coupledGateY ρ k ystar y0 req t + k * req t ≤ ystar then req t else 0

/-- **The gate on the weighted stock, run (Proposition 11.5(a)).** For any nonnegative requests, the gate on
`ȳ` with `k = w' bbar` admits a nonnegative exposure, keeps `ȳ` within `ystar` whenever it admits a positive one,
and so, with the other premises of `coupled_path`, keeps every stock below its threshold on every path:
`0 ≤ X t i ≤ ȳ t / w i ≤ xstar i`. -/
theorem coupled_gate_run [Nonempty ι] (A : ℕ → Matrix ι ι ℝ) (Abar N : Matrix ι ι ℝ) (b : ℕ → ι → ℝ)
    (bbar : ι → ℝ) (req : ℕ → ℝ) (X : ℕ → ι → ℝ) (ρ ystar y0 : ℝ) (xstar : ι → ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 ≤ ρ) (hρw : ∀ j, ρ * coupledW N j ≤ 1)
    (hA : ∀ t i j, 0 ≤ A t i j ∧ A t i j ≤ Abar i j) (hb : ∀ t i, 0 ≤ b t i ∧ b t i ≤ bbar i)
    (hreq : ∀ t, 0 ≤ req t) (hX0 : ∀ i, 0 ≤ X 0 i)
    (hX : ∀ t i, X (t + 1) i = ∑ j, A t i j * X t j +
      coupledGateAdm ρ (∑ i, coupledW N i * bbar i) ystar y0 req t * b t i)
    (hy0 : ∑ i, coupledW N i * X 0 i ≤ y0) (hstart : y0 ≤ ystar) (hys : ∀ i, ystar ≤ coupledW N i * xstar i) :
    ∀ t i, 0 ≤ X t i ∧ X t i ≤ coupledGateY ρ (∑ i, coupledW N i * bbar i) ystar y0 req t / coupledW N i ∧
      coupledGateY ρ (∑ i, coupledW N i * bbar i) ystar y0 req t / coupledW N i ≤ xstar i := by
  sorry

/-- **A constant exposure admitted forever (Proposition 11.5(a), last claim).** With `ρ ≤ 1`, `k ≥ 0`, a start
`0 ≤ y0 ≤ ystar` and a constant request `e ≥ 0` with `k · e ≤ ρ · ystar` (that is, `e ≤ ρ y* / (w' bbar)`), the
gate on the weighted stock admits `e` in every round. -/
theorem coupled_constant_admitted (ρ k ystar y0 e : ℝ) (hρ1 : ρ ≤ 1) (hk : 0 ≤ k) (he : 0 ≤ e)
    (hy0 : 0 ≤ y0) (hstart : y0 ≤ ystar) (hke : k * e ≤ ρ * ystar) :
    ∀ t, coupledGateAdm ρ k ystar y0 (fun _ => e) t = e := by
  sorry

/-- **With the rates at their bounds the stocks tend to `N bbar e` (Proposition 11.5(b)).** Let `N (1 − Abar) = 1`
with `N, Abar ≥ 0`, `0 < ρ` with `ρ · w j ≤ 1`, and let the stocks follow `X (t + 1) = Abar X t + e · bbar` from
any start, with a constant exposure `e`. Writing `L = N (e · bbar)`, every stock is within
`(1 − ρ)^t · Σ_j w j |X 0 j − L j|` of `L` in round `t`, so `X t i → L i`. -/
theorem coupled_tends [Nonempty ι] (Abar N : Matrix ι ι ℝ) (bbar : ι → ℝ) (e ρ : ℝ) (X : ℕ → ι → ℝ)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hX : ∀ t i, X (t + 1) i = ∑ j, Abar i j * X t j + e * bbar i) :
    (∀ t i, |X t i - ∑ k, N i k * (e * bbar k)| ≤
        (1 - ρ) ^ t * ∑ j, coupledW N j * |X 0 j - ∑ k, N j k * (e * bbar k)|) ∧
    ∀ i, Tendsto (fun t => X t i) atTop (𝓝 (∑ k, N i k * (e * bbar k))) := by
  sorry

/-- **No sound gate admits more (Proposition 11.5(b)).** Under the premises of `coupled_tends`, if
`(N bbar e)_i > xstar i` for some stock `i`, then the path with every rate at its bound and the constant exposure
`e` admitted in every round passes `xstar i` in some round; so no gate that keeps every path within the bounds below
the thresholds admits `e` forever. -/
theorem coupled_no_sound_gate [Nonempty ι] (Abar N : Matrix ι ι ℝ) (bbar : ι → ℝ) (e ρ : ℝ) (X : ℕ → ι → ℝ)
    (xstar : ι → ℝ) (i : ι)
    (hN : ∀ i j, 0 ≤ N i j) (hA : ∀ i j, 0 ≤ Abar i j) (hinv : N * (1 - Abar) = 1) (hρ0 : 0 < ρ)
    (hρw : ∀ j, ρ * coupledW N j ≤ 1) (hX : ∀ t i, X (t + 1) i = ∑ j, Abar i j * X t j + e * bbar i)
    (hover : xstar i < ∑ k, N i k * (e * bbar k)) :
    ∃ t, xstar i < X t i := by
  sorry

/-! ### Part (c): modes certified one at a time -/

/-- The first mode of Proposition 11.5(c): rows `(0.95, 1)` and `(0, 0.95)`. -/
noncomputable def coupledM1 : Matrix (Fin 2) (Fin 2) ℝ := !![19 / 20, 1; 0, 19 / 20]

/-- The second mode of Proposition 11.5(c): rows `(0.95, 0)` and `(1, 0.95)`. -/
noncomputable def coupledM2 : Matrix (Fin 2) (Fin 2) ℝ := !![19 / 20, 0; 1, 19 / 20]

/-- The two modes alternated: round `t + 1` (from `t` to `t + 1`) uses the first mode when `t` is even. -/
noncomputable def coupledAlt (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := if t % 2 = 0 then coupledM1 else coupledM2

/-- **Each mode is stable alone (Proposition 11.5(c)).** Every complex eigenvalue of either mode is `19/20`, and
`19/20` is an eigenvalue of each: their spectral radii are `0.95`. -/
theorem coupled_modes_radius :
    (∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → coupledM1.map (fun x : ℝ => (x : ℂ)) *ᵥ v = μ • v → μ = 19 / 20) ∧
    (∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → coupledM2.map (fun x : ℝ => (x : ℂ)) *ᵥ v = μ • v → μ = 19 / 20) ∧
    coupledM1 *ᵥ ![1, 0] = (19 / 20 : ℝ) • ![1, 0] ∧ coupledM2 *ᵥ ![0, 1] = (19 / 20 : ℝ) • ![0, 1] := by
  sorry

/-- **The entrywise upper matrix of the two modes (Proposition 11.5(c), prose).** `!![0.95, 1; 1, 0.95]` has every
complex eigenvalue of modulus at most `39/20`, and `39/20` is an eigenvalue (eigenvector `(1, 1)`): its spectral
radius is `1.95`. -/
theorem coupled_upper_radius :
    (∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 →
      (!![19 / 20, 1; 1, 19 / 20] : Matrix (Fin 2) (Fin 2) ℝ).map (fun x : ℝ => (x : ℂ)) *ᵥ v = μ • v →
      ‖μ‖ ≤ 39 / 20) ∧
    (!![19 / 20, 1; 1, 19 / 20] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![1, 1] = (39 / 20 : ℝ) • ![1, 1] := by
  sorry

/-- The product of two rounds, the first mode then the second: `M2 · M1`. -/
theorem coupled_product : coupledM2 * coupledM1 = !![361 / 400, 19 / 20; 19 / 20, 761 / 400] := by
  sorry

/-- The largest eigenvalue of `M2 · M1`: `(561/200 + √4.61) / 2`. -/
noncomputable def coupledRadius : ℝ := (561 / 200 + Real.sqrt (461 / 100)) / 2

/-- **Alternating the modes (Proposition 11.5(c)).** The product of two rounds, `M2 · M1`, has every complex
eigenvalue of modulus at most `r = (561/200 + √4.61)/2`, and `r` is an eigenvalue with eigenvector
`(19/20, r − 361/400)`, so `r` is its spectral radius; and `2.4755 ≤ r < 2.4765` (the paper's `2.476`). -/
theorem coupled_product_radius :
    (∀ (μ : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → (coupledM2 * coupledM1).map (fun x : ℝ => (x : ℂ)) *ᵥ v = μ • v →
      ‖μ‖ ≤ coupledRadius) ∧
    (coupledM2 * coupledM1) *ᵥ ![19 / 20, coupledRadius - 361 / 400] =
      coupledRadius • ![19 / 20, coupledRadius - 361 / 400] ∧
    (24755 / 10000 : ℝ) ≤ coupledRadius ∧ coupledRadius < 24765 / 10000 := by
  sorry

/-- **Alternation grows the stock without bound (Proposition 11.5(c)).** For any path alternating the two modes
(round `t + 1` applies the first mode when `t` is even, the second otherwise), with no exposure, from a start at
least `c · (1, 2)` with `c ≥ 0`, the stock after `2k` rounds is at least `c · 2^k · (1, 2)`. -/
theorem coupled_alternation_grows (X : ℕ → Fin 2 → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hX : ∀ t i, X (t + 1) i = ∑ j, coupledAlt t i j * X t j) (h0 : c ≤ X 0 0 ∧ 2 * c ≤ X 0 1) :
    ∀ k, c * 2 ^ k ≤ X (2 * k) 0 ∧ 2 * (c * 2 ^ k) ≤ X (2 * k) 1 := by
  sorry

/-- **The alternated stock after 20 rounds (Proposition 11.5, prose).** From `(1/100, 0)` with no exposure,
alternating the two modes (the first in odd rounds) gives after `20` rounds a stock in `[23.13, 23.14) × [38.32, 38.33)`
(the paper's `(23.1, 38.3)`), the exact values being
`242607157408884603277997293601 / 10485760000000000000000000000` and
`2009228447766144578102849379 / 52428800000000000000000000`. -/
theorem worked_coupled_alternation (X : ℕ → Fin 2 → ℝ)
    (hX : ∀ t i, X (t + 1) i = ∑ j, coupledAlt t i j * X t j) (h0 : X 0 0 = 1 / 100 ∧ X 0 1 = 0) :
    X 20 0 = 242607157408884603277997293601 / 10485760000000000000000000000 ∧
    X 20 1 = 2009228447766144578102849379 / 52428800000000000000000000 ∧
    (2313 / 100 : ℝ) ≤ X 20 0 ∧ X 20 0 < 2314 / 100 ∧ (3832 / 100 : ℝ) ≤ X 20 1 ∧ X 20 1 < 3833 / 100 := by
  sorry

/-! ### The worked example of Proposition 11.5 -/

/-- The example's upper matrix: recovery `1/20` for each stock, feeding up to `1/50` each way. -/
noncomputable def coupledAbarEx : Matrix (Fin 2) (Fin 2) ℝ := !![19 / 20, 1 / 50; 1 / 50, 19 / 20]

/-- The example's `N = (1 − Abar)⁻¹`. -/
noncomputable def coupledNEx : Matrix (Fin 2) (Fin 2) ℝ := !![500 / 21, 200 / 21; 200 / 21, 500 / 21]

/-- The example's potency bound: exposure adds `1/10` to the first stock and nothing to the second. -/
noncomputable def coupledBEx : Fin 2 → ℝ := ![1 / 10, 0]

/-- The example's thresholds `1` and `1/2`. -/
noncomputable def coupledXEx : Fin 2 → ℝ := ![1, 1 / 2]

/-- **The worked example (Proposition 11.5, examples/coupled_stocks.py).** `N` is the nonnegative inverse of
`1 − Abar`; the weights are `(100/3, 100/3)`, so `ρ = 3/100` (`ρ · w j = 1`); `y* = min_i w_i x*_i = 50/3` (attained
at the second stock); `w' bbar = 10/3`; the weighted gate sustains `ρ y* / (w' bbar) = 3/20 = 0.15` a round;
`N bbar = (50/21, 20/21)`, so a constant exposure `e ≥ 0` has `N bbar e ≤ x*` exactly when `e ≤ 21/50 = 0.42`; at
`e = 1/2` the stocks tend to `(25/21, 10/21)`, the first above its threshold `1` (`1.19 ≤ 25/21 < 1.195`); and the
first stock gated alone by Proposition 11.4 (recovery `1/20`, potency `1/10`, threshold `1`) admits
`(1/20) · 1 / (1/10) = 1/2` a round. -/
theorem worked_coupled_example :
    coupledNEx * (1 - coupledAbarEx) = 1 ∧ (∀ i j, 0 ≤ coupledNEx i j) ∧ (∀ i j, 0 ≤ coupledAbarEx i j) ∧
    (∀ j, coupledW coupledNEx j = 100 / 3) ∧ (∀ j, (3 / 100 : ℝ) * coupledW coupledNEx j = 1) ∧
    (∀ i, (50 / 3 : ℝ) ≤ coupledW coupledNEx i * coupledXEx i) ∧ coupledW coupledNEx 1 * coupledXEx 1 = 50 / 3 ∧
    ∑ i, coupledW coupledNEx i * coupledBEx i = 10 / 3 ∧
    (3 / 100 : ℝ) * (50 / 3) / (10 / 3) = 3 / 20 ∧
    (∑ k, coupledNEx 0 k * coupledBEx k = 50 / 21 ∧ ∑ k, coupledNEx 1 k * coupledBEx k = 20 / 21) ∧
    (∀ e : ℝ, 0 ≤ e → ((∀ i, ∑ k, coupledNEx i k * (e * coupledBEx k) ≤ coupledXEx i) ↔ e ≤ 21 / 50)) ∧
    (∑ k, coupledNEx 0 k * (1 / 2 * coupledBEx k) = 25 / 21 ∧
      ∑ k, coupledNEx 1 k * (1 / 2 * coupledBEx k) = 10 / 21) ∧
    (1 : ℝ) < 25 / 21 ∧ (119 / 100 : ℝ) ≤ 25 / 21 ∧ (25 / 21 : ℝ) < 1195 / 1000 ∧
    (1 / 20 : ℝ) * 1 / (1 / 10) = 1 / 2 := by
  sorry

/-- **The example's gate sustains `0.15` and no sound gate more than `0.42` (Proposition 11.5(a)–(b)).** In the
worked example, the weighted gate with `ρ = 3/100`, `k = w' bbar = 10/3` and `y* = 50/3` admits a constant request
`3/20` in every round from any start `0 ≤ y0 ≤ 50/3`; and for any constant exposure `e > 21/50`, the path with
every rate at its bound passes the first stock's threshold `1` in some round, from any start. -/
theorem worked_coupled_rates :
    (∀ y0 : ℝ, 0 ≤ y0 → y0 ≤ 50 / 3 → ∀ t,
      coupledGateAdm (3 / 100) (10 / 3) (50 / 3) y0 (fun _ => 3 / 20) t = 3 / 20) ∧
    (∀ (e : ℝ) (X : ℕ → Fin 2 → ℝ), 21 / 50 < e →
      (∀ t i, X (t + 1) i = ∑ j, coupledAbarEx i j * X t j + e * coupledBEx i) →
      ∃ t, coupledXEx 0 < X t 0) := by
  sorry

end Coupled

/-! ## Proposition 11.6: a stock bounded only in mean -/

section Mean

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators unitInterval

/-- (helper) The factors after round `t` through round `T`: `∏_{u = t+1}^{T} (1 − c u / xs)`. -/
noncomputable def meanPi (c : ℕ → ℝ) (xs : ℝ) (T t : ℕ) : ℝ :=
  ∏ u ∈ Finset.range (T - t), (1 - c (t + 1 + u) / xs)

/-- (helper) The paths alive at round `t`: below `xs` in every round through `t`. -/
def meanAlive {Ω : Type*} (X : ℕ → Ω → ℝ) (xs : ℝ) (t : ℕ) : Set Ω := {ω | ∀ s ≤ t, X s ω < xs}

/-- (helper) The killed potential of the proof: `1` once the stock has reached `xs`, else
`(1 − π_t) + (π_t / xs) · X_t`. -/
noncomputable def meanZ {Ω : Type*} (X : ℕ → Ω → ℝ) (xs : ℝ) (c : ℕ → ℝ) (T t : ℕ) (ω : Ω) : ℝ :=
  (meanAlive X xs t)ᶜ.indicator (fun _ => (1 : ℝ)) ω +
    (meanAlive X xs t).indicator (fun ω => (1 - meanPi c xs T t) + (meanPi c xs T t / xs) * X t ω) ω

/-- **A stock bounded only in mean, finite horizon (Proposition 11.6(a)).** On a probability space with a
filtration `ℱ`, let the stock `X t ≥ 0` be adapted and integrable, let `xs > 0`, `0 ≤ ρ ≤ 1`, and let the
increments `c t` (the paper's `ν̄ ē_t`, for round `t ≥ 1`) satisfy `0 ≤ c t ≤ ρ · xs`. If, given every past, the
next stock is at most `(1 − ρ) X_t + c_{t+1}` in mean, stated as `∫_A X_{t+1} ≤ ∫_A ((1 − ρ) X_t + c_{t+1})` for every
event `A` of the history through `t`, then for every horizon `T` the chance that the stock reaches `xs` in some
round `t ≤ T` is at most `1 − (1 − E[X_0]/xs) · ∏_{t=1}^{T} (1 − c_t/xs)`, and that is at most
`E[X_0]/xs + Σ_{t=1}^{T} c_t/xs`. -/
theorem mean_cross_le {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (xs ρ : ℝ) (T : ℕ)
    (hxs : 0 < xs) (hρ1 : ρ ≤ 1) (hc : ∀ t, 0 ≤ c t ∧ c t ≤ ρ * xs)
    (hadapt : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hX : ∀ t ω, 0 ≤ X t ω) (hint : ∀ t, Integrable (X t) μ)
    (hstep : ∀ t (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫ ω in A, X (t + 1) ω ∂μ ≤ ∫ ω in A, ((1 - ρ) * X t ω + c (t + 1)) ∂μ) :
    μ.real {ω | ∃ t ≤ T, xs ≤ X t ω} ≤
        1 - (1 - (∫ ω, X 0 ω ∂μ) / xs) * ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ∧
      1 - (1 - (∫ ω, X 0 ω ∂μ) / xs) * ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ≤
        (∫ ω, X 0 ω ∂μ) / xs + ∑ t ∈ Finset.Icc 1 T, c t / xs := by
  sorry

/-- **The same with the premise as a conditional expectation (Proposition 11.6(a)).** With every hypothesis of
`mean_cross_le` except the premise, which is now `E[X_{t+1} | ℱ_t] ≤ (1 − ρ) X_t + c_{t+1}` almost surely, the same
two bounds hold. -/
theorem mean_cross_le_condExp {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (xs ρ : ℝ) (T : ℕ)
    (hxs : 0 < xs) (hρ1 : ρ ≤ 1) (hc : ∀ t, 0 ≤ c t ∧ c t ≤ ρ * xs)
    (hadapt : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hX : ∀ t ω, 0 ≤ X t ω) (hint : ∀ t, Integrable (X t) μ)
    (hce : ∀ t, μ[X (t + 1) | ℱ t] ≤ᵐ[μ] fun ω => (1 - ρ) * X t ω + c (t + 1)) :
    μ.real {ω | ∃ t ≤ T, xs ≤ X t ω} ≤
        1 - (1 - (∫ ω, X 0 ω ∂μ) / xs) * ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ∧
      1 - (1 - (∫ ω, X 0 ω ∂μ) / xs) * ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ≤
        (∫ ω, X 0 ω ∂μ) / xs + ∑ t ∈ Finset.Icc 1 T, c t / xs := by
  sorry

/-- **A stock bounded only in mean, unbounded horizon (Proposition 11.6(a)).** Under the hypotheses of
`mean_cross_le` and `E[X_0] ≤ xs`, the chance that the stock ever reaches `xs` is at most
`1 − (1 − E[X_0]/xs) · P∞`, with `P∞ = inf_T ∏_{t=1}^{T} (1 − c_t/xs)`, the infinite product, which is also the
limit of the finite products. -/
theorem mean_cross_unbounded {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (c : ℕ → ℝ) (xs ρ : ℝ)
    (hxs : 0 < xs) (hρ1 : ρ ≤ 1) (hc : ∀ t, 0 ≤ c t ∧ c t ≤ ρ * xs)
    (hadapt : ∀ t, StronglyMeasurable[ℱ t] (X t)) (hX : ∀ t ω, 0 ≤ X t ω) (hint : ∀ t, Integrable (X t) μ)
    (hstart : ∫ ω, X 0 ω ∂μ ≤ xs)
    (hstep : ∀ t (A : Set Ω), MeasurableSet[ℱ t] A →
      ∫ ω in A, X (t + 1) ω ∂μ ≤ ∫ ω in A, ((1 - ρ) * X t ω + c (t + 1)) ∂μ) :
    μ.real {ω | ∃ t, xs ≤ X t ω} ≤
        1 - (1 - (∫ ω, X 0 ω ∂μ) / xs) * ⨅ T, ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ∧
      Tendsto (fun T => ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs)) atTop
        (𝓝 (⨅ T, ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs))) := by
  sorry

/-- **When the infinite product is positive (Proposition 11.6(c)).** For `xs > 0` and `0 ≤ c t ≤ xs`, the infinite
product `inf_T ∏_{t=1}^{T} (1 − c_t/xs)` is positive exactly when every factor is (`c t < xs` for `t ≥ 1`) and the
increments are summable. -/
theorem mean_prod_pos_iff_summable (c : ℕ → ℝ) (xs : ℝ) (hxs : 0 < xs) (hc : ∀ t, 0 ≤ c t ∧ c t ≤ xs) :
    0 < ⨅ T, ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs) ↔ (∀ t, 1 ≤ t → c t < xs) ∧ Summable c := by
  sorry

/-- **When the unbounded bound is below one (Proposition 11.6(c)).** With `xs > 0`, `0 ≤ c t ≤ xs` and
`0 ≤ m ≤ xs` (`m` the mean start `E[X_0]`), the bound `1 − (1 − m/xs) · P∞` of `mean_cross_unbounded` is below one
exactly when `m < xs`, every `c t < xs` (`t ≥ 1`), and `Σ c t < ∞`. -/
theorem mean_bound_lt_one_iff (c : ℕ → ℝ) (xs m : ℝ) (hxs : 0 < xs) (hc : ∀ t, 0 ≤ c t ∧ c t ≤ xs)
    (hm : m ≤ xs) :
    1 - (1 - m / xs) * (⨅ T, ∏ t ∈ Finset.Icc 1 T, (1 - c t / xs)) < 1 ↔
      m < xs ∧ (∀ t, 1 ≤ t → c t < xs) ∧ Summable c := by
  sorry

/-- **A constant inflow is reached with certainty (Proposition 11.6(c)).** For `0 < q ≤ 1` and any `p0`, the
crossing chance `1 − (1 − p0)(1 − q)^T` of the jump process tends to `1`. -/
theorem mean_constant_certain (p0 q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    Tendsto (fun T : ℕ => 1 - (1 - p0) * (1 - q) ^ T) atTop (𝓝 1) := by
  sorry

/-- **The law of one round of the jump process (Proposition 11.6(b)).** On `Bool` (`true`: the stock is at `xs`),
`true` with chance `p0` in round `0` and with chance `q` in every later round. -/
noncomputable def jumpLaw (p0 q : unitInterval) (t : ℕ) : Measure Bool :=
  bernoulliMeasure true false (if t = 0 then p0 else q)

/-- (helper) Each round's law is a probability measure. -/
instance jumpLaw_prob (p0 q : unitInterval) (t : ℕ) : IsProbabilityMeasure (jumpLaw p0 q t) := by
  unfold jumpLaw; infer_instance

/-- **The jump process's law on paths (Proposition 11.6(b)).** The rounds are independent, with the laws
`jumpLaw p0 q`. -/
noncomputable def jumpMeasure (p0 q : unitInterval) : Measure (ℕ → Bool) := Measure.infinitePi (jumpLaw p0 q)

/-- **The jump process (Proposition 11.6(b)).** The stock in round `t` is `xs` when the round's draw is `true`,
and `0` otherwise. -/
def jumpX (xs : ℝ) (t : ℕ) (ω : ℕ → Bool) : ℝ := if ω t then xs else 0

/-- (helper) The law on paths is a probability measure. -/
instance jumpMeasure_prob (p0 q : unitInterval) : IsProbabilityMeasure (jumpMeasure p0 q) := by
  unfold jumpMeasure; infer_instance

/-- **The jump process attains the bound (Proposition 11.6(b)).** For `xs > 0`, `p0, q ∈ [0, 1]` and every
recovery `ρ` with `q ≤ ρ ≤ 1` (full recovery `ρ = 1` included), the jump process under its law, with the filtration
of the first rounds (`Filtration.piLE`), meets every hypothesis of `mean_cross_le` with `c t = q · xs`: it is adapted,
nonnegative and integrable, `0 ≤ q xs ≤ ρ xs`, and `∫_A X_{t+1} ≤ ∫_A ((1 − ρ) X_t + q xs)` for every event `A` of the
first `t` rounds; its mean start is `p0 · xs`; and its chance of reaching `xs` within `T` rounds is exactly
`1 − (1 − p0)(1 − q)^T`, which is the bound `1 − (1 − E[X_0]/xs) ∏_{t=1}^{T} (1 − c_t/xs)` of part (a). -/
theorem mean_jump_attains (xs : ℝ) (hxs : 0 < xs) (p0 q : unitInterval) (ρ : ℝ) (hqρ : (q : ℝ) ≤ ρ) (hρ1 : ρ ≤ 1)
    (T : ℕ) :
    (∀ t, StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ => Bool) t] (jumpX xs t)) ∧
    (∀ t ω, 0 ≤ jumpX xs t ω) ∧ (∀ t, Integrable (jumpX xs t) (jumpMeasure p0 q)) ∧
    (0 ≤ (q : ℝ) * xs ∧ (q : ℝ) * xs ≤ ρ * xs) ∧
    (∀ t (A : Set (ℕ → Bool)), MeasurableSet[Filtration.piLE (X := fun _ : ℕ => Bool) t] A →
      ∫ ω in A, jumpX xs (t + 1) ω ∂(jumpMeasure p0 q) ≤
        ∫ ω in A, ((1 - ρ) * jumpX xs t ω + (q : ℝ) * xs) ∂(jumpMeasure p0 q)) ∧
    ∫ ω, jumpX xs 0 ω ∂(jumpMeasure p0 q) = (p0 : ℝ) * xs ∧
    (jumpMeasure p0 q).real {ω | ∃ t ≤ T, xs ≤ jumpX xs t ω} = 1 - (1 - (p0 : ℝ)) * (1 - (q : ℝ)) ^ T ∧
    1 - (1 - (p0 : ℝ)) * (1 - (q : ℝ)) ^ T =
      1 - (1 - ((p0 : ℝ) * xs) / xs) * ∏ _t ∈ Finset.Icc 1 T, (1 - (q : ℝ) * xs / xs) := by
  sorry

/-- **The numbers of the example (Proposition 11.6, examples/stock_mean.out).** With `x* = 1`, `ν̄ = 1/10` and the
exposure `1/2` that pathwise bounds sustain forever at `ϱ = 1/20`, so `c_t = ν̄ ē = 1/20`, from `E[X_0] = 0` the bound
of part (a) is `1 − (19/20)^T`: `0.40` within `10` rounds (`0.401263`) and `0.954` within `60` (`0.953930`). The
largest constant exposure whose bound within `60` rounds is at most `1/100` is
`e* = 10 · (1 − (99/100)^(1/60))`: its bound is exactly `1/100`, an exposure `e ∈ [0, 10]` has bound at most `1/100`
exactly when `e ≤ e*`, and `0.001674 < e* < 0.001675` (printed `0.0017`), which is between `0.003348` and `0.00335`
of the steady `1/2` (printed "a third of one percent"). -/
theorem worked_mean :
    (1 - (1 - (0 : ℝ) / 1) * ∏ _t ∈ Finset.Icc 1 10, (1 - (1 / 10 * (1 / 2) : ℝ) / 1) = 1 - (19 / 20) ^ 10 ∧
      (0.4012 : ℝ) ≤ 1 - (19 / 20) ^ 10 ∧ (1 : ℝ) - (19 / 20) ^ 10 < 0.4013) ∧
    (1 - (1 - (0 : ℝ) / 1) * ∏ _t ∈ Finset.Icc 1 60, (1 - (1 / 10 * (1 / 2) : ℝ) / 1) = 1 - (19 / 20) ^ 60 ∧
      (0.9539 : ℝ) ≤ 1 - (19 / 20) ^ 60 ∧ (1 : ℝ) - (19 / 20) ^ 60 < 0.9540) ∧
    (1 - (1 - (0 : ℝ) / 1) * ∏ _t ∈ Finset.Icc 1 60,
        (1 - (1 / 10 * (10 * (1 - (99 / 100 : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹)) : ℝ) / 1) = 1 / 100) ∧
    (∀ e : ℝ, 0 ≤ e → e ≤ 10 →
      (1 - (1 - (0 : ℝ) / 1) * ∏ _t ∈ Finset.Icc 1 60, (1 - (1 / 10 * e : ℝ) / 1) ≤ 1 / 100 ↔
        e ≤ 10 * (1 - (99 / 100 : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹))) ∧
    ((0.001674 : ℝ) < 10 * (1 - (99 / 100 : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹) ∧
      10 * (1 - (99 / 100 : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹) < 0.001675) ∧
    ((0.003348 : ℝ) < 10 * (1 - (99 / 100 : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹) / (1 / 2) ∧
      10 * (1 - (99 / 100 : ℝ) ^ ((60 : ℕ) : ℝ)⁻¹) / (1 / 2) < 0.00335) := by
  sorry

end Mean

/-! ## Propositions 11.1, 11.2, 11.11 and the size of a harm -/

section Design

open scoped BigOperators

/-! ### Proposition 11.1: a window moved forward -/

/-- **A window moved forward (Proposition 11.1).** Let `p s ≤ 1` (the paper's `p_s ∈ [0, 1]`) be the conditional
risk of round `s : ℤ`, rising by at most `d` a round, `p (s + 1) ≤ p s + d`. If `U` bounds the mean of `p` over the
`w ≥ 1` rounds `s = t − L − i`, `i < w` (the rounds `t − L − w + 1, …, t − L`, which end `L` rounds before `t`), then
`p (t + 1) ≤ min 1 (U + d · (L + (w + 1) / 2))`. Neither `d ≥ 0` nor `p ≥ 0` is needed. -/
theorem window_moved (p : ℤ → ℝ) (d U : ℝ) (t : ℤ) (L w : ℕ) (hw : 0 < w)
    (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) (hrise : ∀ s, p (s + 1) ≤ p s + d)
    (hmean : (∑ i ∈ Finset.range w, p (t - L - i)) / w ≤ U) :
    p (t + 1) ≤ min 1 (U + d * ((L : ℝ) + ((w : ℝ) + 1) / 2)) := by
  sorry

/-- **A window moved forward, with weights (Proposition 11.1).** With weights `ω s ≥ 0` summing to `1` over a finite
set `S` of past rounds `s ≤ t`, a risk that rises by at most `d` a round satisfies
`p (t + 1) ≤ Σ_s ω s · p s + d · Σ_s ω s · (t + 1 − s)`: the weighted mean plus `d` times the weighted mean age. -/
theorem window_weighted (p : ℤ → ℝ) (d : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ)
    (hrise : ∀ s, p (s + 1) ≤ p s + d) (hω : ∀ s ∈ S, 0 ≤ ω s) (hω1 : ∑ s ∈ S, ω s = 1)
    (hS : ∀ s ∈ S, s ≤ t) :
    p (t + 1) ≤ ∑ s ∈ S, ω s * p s + d * ∑ s ∈ S, ω s * ((t + 1 - s : ℤ) : ℝ) := by
  sorry

/-- **A window moved forward, with weights and a bound (Proposition 11.1).** If moreover `p s ≤ 1` and `U` bounds the
weighted mean, `p (t + 1) ≤ min 1 (U + d · Σ_s ω s · (t + 1 − s))`. -/
theorem window_weighted_min (p : ℤ → ℝ) (d U : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ)
    (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) (hrise : ∀ s, p (s + 1) ≤ p s + d) (hω : ∀ s ∈ S, 0 ≤ ω s)
    (hω1 : ∑ s ∈ S, ω s = 1) (hS : ∀ s ∈ S, s ≤ t) (hU : ∑ s ∈ S, ω s * p s ≤ U) :
    p (t + 1) ≤ min 1 (U + d * ∑ s ∈ S, ω s * ((t + 1 - s : ℤ) : ℝ)) := by
  sorry

/-- **The window bound is attained (Proposition 11.1).** For `w ≥ 1`, `d ≥ 0`, `U ≥ d (w − 1) / 2` and
`U + d · (L + (w + 1) / 2) ≤ 1`, some risk path with values in `[0, 1]`, rising by at most `d` a round, has mean exactly
`U` on the window and `p (t + 1) = min 1 (U + d · (L + (w + 1) / 2))`. The path is the linear rise
`U + d · (s − s̄)`, `s̄` the window's mean round, clamped to `[0, 1]` (the clamp is inactive on the window and at
`t + 1`). -/
theorem window_attained (d U : ℝ) (t : ℤ) (L w : ℕ) (hw : 0 < w) (hd : 0 ≤ d)
    (hU : d * ((w : ℝ) - 1) / 2 ≤ U) (hb : U + d * ((L : ℝ) + ((w : ℝ) + 1) / 2) ≤ 1) :
    ∃ p : ℤ → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧ (∀ s, p (s + 1) ≤ p s + d) ∧
      (∑ i ∈ Finset.range w, p (t - L - i)) / w = U ∧
      p (t + 1) = min 1 (U + d * ((L : ℝ) + ((w : ℝ) + 1) / 2)) := by
  sorry

/-- **The worked windows (Proposition 11.1, examples/design_screens.out part C).** With `U = 6/1000`, `d = 2/10000`
and `w = 20`, a reporting lag of `5` rounds gives the bound `91/10000` and a lag of `15` gives `111/10000` (the paper's
`0.0091` and `0.0111`): every path that meets the premises with those inputs is below them in the next round. -/
theorem worked_window :
    min (1 : ℝ) (6 / 1000 + 2 / 10000 * (((5 : ℕ) : ℝ) + (((20 : ℕ) : ℝ) + 1) / 2)) = 91 / 10000 ∧
    min (1 : ℝ) (6 / 1000 + 2 / 10000 * (((15 : ℕ) : ℝ) + (((20 : ℕ) : ℝ) + 1) / 2)) = 111 / 10000 ∧
    (∀ (p : ℤ → ℝ) (t : ℤ), (∀ s, 0 ≤ p s ∧ p s ≤ 1) → (∀ s, p (s + 1) ≤ p s + 2 / 10000) →
      (∑ i ∈ Finset.range 20, p (t - (5 : ℕ) - i)) / (20 : ℕ) ≤ 6 / 1000 → p (t + 1) ≤ 91 / 10000) ∧
    (∀ (p : ℤ → ℝ) (t : ℤ), (∀ s, 0 ≤ p s ∧ p s ≤ 1) → (∀ s, p (s + 1) ≤ p s + 2 / 10000) →
      (∑ i ∈ Finset.range 20, p (t - (15 : ℕ) - i)) / (20 : ℕ) ≤ 6 / 1000 → p (t + 1) ≤ 111 / 10000) := by
  sorry

/-- The window trade-off of examples/design_screens.py part C: `100` clean observations a round over a window of `w`
rounds certify a mean risk below `1 − δ^{1/(100 w)}` at level `δ = 1/8000` (the zero-event bound), and with
`d = 2/10000` and a lag of `5` Proposition 11.1 adds `d · (5 + (w + 1)/2)`. -/
noncomputable def windowBound (w : ℕ) : ℝ :=
  1 - (1 / 8000 : ℝ) ^ ((1 : ℝ) / (100 * w)) + 2 / 10000 * (5 + ((w : ℝ) + 1) / 2)

/-- **The window trade-off (Proposition 11.1, examples/design_screens.out part C).** With `100` clean observations a
round at level `1/8000`, `d = 2/10000` and a lag of `5`, the bound of a window of `30` rounds lies in
`[0.00705, 0.00715)` (the paper's `0.0071`), that of a window of `200` in `[0.02150, 0.02160)` (the paper's `0.0216`),
and the window of `30` rounds is the best: every other window `w ≥ 1` gives a strictly larger bound. -/
theorem worked_window_tradeoff :
    (0.00705 ≤ windowBound 30 ∧ windowBound 30 < 0.00715) ∧
    (0.02150 ≤ windowBound 200 ∧ windowBound 200 < 0.02160) ∧
    (∀ w : ℕ, 1 ≤ w → w ≠ 30 → windowBound 30 < windowBound w) := by
  sorry

/-! ### Proposition 11.2: a pooled record at one site -/

/-- **A pooled record at one site (Proposition 11.2(1)).** Sites `s` carry shares `w s > 0` of the reference work,
with rates `p s ∈ [0, 1]` and `Σ_s w s · p s ≤ U`. Then `p s ≤ min 1 (U / w s)` at every site. The shares need not
sum to `1`. -/
theorem pooled_site {ι : Type*} [Fintype ι] (w p : ι → ℝ) (U : ℝ) (hw : ∀ s, 0 < w s)
    (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) (hpool : ∑ s, w s * p s ≤ U) (s : ι) : p s ≤ min 1 (U / w s) := by
  sorry

/-- **The site bound is attained (Proposition 11.2(1)).** For `U ≥ 0`, the rates `min 1 (U / w s₀)` at `s₀` and `0`
elsewhere lie in `[0, 1]`, meet the pooled premise, and reach the bound at `s₀`. -/
theorem pooled_site_attained {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (U : ℝ)
    (hw : ∀ s, 0 < w s) (hU : 0 ≤ U) (s₀ : ι) :
    ∃ p : ι → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧ ∑ s, w s * p s ≤ U ∧ p s₀ = min 1 (U / w s₀) := by
  sorry

/-- The dual value of the moved-mix problem at a price `lam`: `lam · U + Σ_s max 0 (w' s − lam · w s)`. -/
noncomputable def pooledDual {ι : Type*} [Fintype ι] (w w' : ι → ℝ) (U lam : ℝ) : ℝ :=
  lam * U + ∑ s, max 0 (w' s - lam * w s)

/-- **Weak duality for a moved mix (Proposition 11.2(2)).** For rates `p s ∈ [0, 1]` with `Σ_s w s · p s ≤ U` and
any `lam ≥ 0`, `Σ_s w' s · p s ≤ lam · U + Σ_s max 0 (w' s − lam · w s)`. -/
theorem pooled_dual_bound {ι : Type*} [Fintype ι] (w w' p : ι → ℝ) (U : ℝ)
    (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) (hpool : ∑ s, w s * p s ≤ U) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∑ s, w' s * p s ≤ pooledDual w w' U lam := by
  sorry

/-- **The moved mix, sharp (Proposition 11.2(2)).** For shares `w s > 0`, new shares `w' s ≥ 0` and `U ≥ 0` there is a
price `lam ≥ 0` and rates `p s ∈ [0, 1]` with `Σ_s w s · p s ≤ U` that are the greedy vector: `p s = 1` where
`w' s / w s > lam`, `p s = 0` where `w' s / w s < lam`, and either the pooled premise binds (`Σ_s w s · p s = U`) or
`lam = 0` (everything fits); its value `Σ_s w' s · p s` equals the dual value at `lam`, so by weak duality it is the
largest value of `Σ_s w' s · q s` over every `q` that meets the premise. This is the paper's "setting `p_s = 1` at
the sites in decreasing order of `w'_s / w_s` until `Σ_s w_s p_s = U`, the last site partly": sites above the
critical ratio `lam` are set to `1`, sites below to `0`, and the sites at `lam` share what remains (any split of it
over sites at the same ratio has the same value). -/
theorem pooled_moved_sharp {ι : Type*} [Fintype ι] [Nonempty ι] (w w' : ι → ℝ) (U : ℝ)
    (hw : ∀ s, 0 < w s) (hw' : ∀ s, 0 ≤ w' s) (hU : 0 ≤ U) :
    ∃ lam : ℝ, 0 ≤ lam ∧ ∃ p : ι → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) ∧ ∑ s, w s * p s ≤ U ∧
      ∑ s, w' s * p s = pooledDual w w' U lam ∧
      (∀ s, lam < w' s / w s → p s = 1) ∧ (∀ s, w' s / w s < lam → p s = 0) ∧
      (lam = 0 ∨ ∑ s, w s * p s = U) ∧
      (∀ q : ι → ℝ, (∀ s, 0 ≤ q s ∧ q s ≤ 1) → ∑ s, w s * q s ≤ U → ∑ s, w' s * q s ≤ ∑ s, w' s * p s) := by
  sorry

/-- **The moved mix, by the ratio alone (Proposition 11.2(2)).** For shares `w s > 0`, new shares `w' s ≥ 0` summing
to `1`, rates `p s ∈ [0, 1]` with `Σ_s w s · p s ≤ U`:
`Σ_s w' s · p s ≤ min 1 (U · max_s w' s / w s)`. -/
theorem pooled_moved_ratio {ι : Type*} [Fintype ι] [Nonempty ι] (w w' p : ι → ℝ) (U : ℝ)
    (hw : ∀ s, 0 < w s) (hw' : ∀ s, 0 ≤ w' s) (hw'1 : ∑ s, w' s = 1)
    (hp : ∀ s, 0 ≤ p s ∧ p s ≤ 1) (hpool : ∑ s, w s * p s ≤ U) :
    ∑ s, w' s * p s ≤ min 1 (U * Finset.univ.sup' Finset.univ_nonempty (fun s => w' s / w s)) := by
  sorry

/-- **The worked pooled records (Proposition 11.2, examples/design_screens.out part B).** (i) A site with `1/100` of
the work and a rate of `2/100`, beside one with `99/100` and a rate of `0`, pools to `1/5000`. (ii) Moving all the work
to the small site, every pair of rates in `[0, 1]` that pools to at most `1/5000` gives at most `1/50` there, and the
rates `(2/100, 0)` give `1/50`. (iii) With three sites `(1/2, 3/10, 1/5)`, `U = 3/10` and the work moved to
`(0, 1/2, 1/2)`: every admissible vector of rates gives at most `2/3`, the rates `(0, 1/3, 1)` meet the premise and
give `2/3`, while the ratio alone gives `U · max_s w'_s / w_s = 3/10 · 5/2 = 3/4`. -/
theorem worked_pooled :
    (1 / 100 : ℝ) * (2 / 100) + 99 / 100 * 0 = 1 / 5000 ∧
    (∀ p : Fin 2 → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) → ∑ s, ![(1 / 100 : ℝ), 99 / 100] s * p s ≤ 1 / 5000 →
      ∑ s, ![(1 : ℝ), 0] s * p s ≤ 1 / 50) ∧
    ∑ s, ![(1 : ℝ), 0] s * ![(2 / 100 : ℝ), 0] s = 1 / 50 ∧
    (∀ p : Fin 3 → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) → ∑ s, ![(1 / 2 : ℝ), 3 / 10, 1 / 5] s * p s ≤ 3 / 10 →
      ∑ s, ![(0 : ℝ), 1 / 2, 1 / 2] s * p s ≤ 2 / 3) ∧
    ∑ s, ![(1 / 2 : ℝ), 3 / 10, 1 / 5] s * ![(0 : ℝ), 1 / 3, 1] s ≤ 3 / 10 ∧
    ∑ s, ![(0 : ℝ), 1 / 2, 1 / 2] s * ![(0 : ℝ), 1 / 3, 1] s = 2 / 3 ∧
    Finset.univ.sup' Finset.univ_nonempty (fun s : Fin 3 => ![(0 : ℝ), 1 / 2, 1 / 2] s / ![(1 / 2 : ℝ), 3 / 10, 1 / 5] s)
      = 5 / 2 ∧
    min (1 : ℝ) (3 / 10 * (5 / 2)) = 3 / 4 := by
  sorry

/-! ### Proposition 11.11: the size of a harm -/

/-- The envelope `Ū_k = min(1, U_1, …, U_k)`, with `Ū_0 = 1`. -/
noncomputable def layerEnv (U : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => min (layerEnv U k) (U (k + 1))

/-- The tail `Pr(Y ≥ k) = Σ_{j=k}^{K} P j` of a law `P` on `{0, …, K}`. -/
noncomputable def layerTail (P : ℕ → ℝ) (K k : ℕ) : ℝ := ∑ j ∈ Finset.Ico k (K + 1), P j

/-- **The size of a harm (Proposition 11.11).** Let `Y ∈ {0, …, K}` have law `P` (nonnegative, summing to `1`), let
`U k` bound `Pr(Y ≥ k)` for `k = 1, …, K`, and let `Ū_k = min(1, U_1, …, U_k)`. For every nondecreasing `g`,
`E[g(Y)] = Σ_{k ≤ K} P k · g k ≤ g 0 + Σ_{k=1}^{K} (g k − g (k − 1)) · Ū_k` (the sum written over `k < K` with
`k + 1` in place of `k`). -/
theorem layer_cake_le (K : ℕ) (P U g : ℕ → ℝ) (hP : ∀ k, 0 ≤ P k)
    (hsum : ∑ k ∈ Finset.range (K + 1), P k = 1) (htail : ∀ k, 1 ≤ k → k ≤ K → layerTail P K k ≤ U k)
    (hg : Monotone g) :
    ∑ k ∈ Finset.range (K + 1), P k * g k ≤ g 0 + ∑ k ∈ Finset.range K, (g (k + 1) - g k) * layerEnv U (k + 1) := by
  sorry

/-- **The size of a harm, attained (Proposition 11.11).** For bounds `U k ≥ 0` (`k ≥ 1`) the law
`Pr(Y = k) = Ū_k − Ū_{k+1}` (`Ū_{K+1} = 0`) on `{0, …, K}` is a law, has `Pr(Y ≥ k) = Ū_k ≤ U k` for `1 ≤ k ≤ K`, and
for every `g` its mean `E[g(Y)]` equals `g 0 + Σ_{k=1}^{K} (g k − g (k − 1)) · Ū_k`. -/
theorem layer_cake_attained (K : ℕ) (U g : ℕ → ℝ) (hU : ∀ k, 1 ≤ k → 0 ≤ U k) :
    ∃ P : ℕ → ℝ, (∀ k, 0 ≤ P k) ∧ ∑ k ∈ Finset.range (K + 1), P k = 1 ∧
      (∀ k, 1 ≤ k → k ≤ K → layerTail P K k ≤ U k) ∧ (∀ k, k ≤ K → layerTail P K k = layerEnv U k) ∧
      ∑ k ∈ Finset.range (K + 1), P k * g k =
        g 0 + ∑ k ∈ Finset.range K, (g (k + 1) - g k) * layerEnv U (k + 1) := by
  sorry

/-- The worked bounds `(1/100, 2/100, 1/1000)` at one, two and three people. -/
noncomputable def sizeU (k : ℕ) : ℝ := if k = 1 then 1 / 100 else if k = 2 then 2 / 100 else 1 / 1000

/-- **The worked envelope (Proposition 11.11, examples/design_screens.out part H).** For the bounds
`(1/100, 2/100, 1/1000)` on `Pr(Y ≥ 1), Pr(Y ≥ 2), Pr(Y ≥ 3)`: summed as they stand they give `31/1000`; the envelope is
`(1/100, 1/100, 1/1000)`, so every law on `{0, …, 3}` that meets the bounds has `E[Y] ≤ 21/1000`, and a law that meets
them has `E[Y] = 21/1000`. -/
theorem worked_size_envelope :
    sizeU 1 + sizeU 2 + sizeU 3 = 31 / 1000 ∧
    layerEnv sizeU 1 = 1 / 100 ∧ layerEnv sizeU 2 = 1 / 100 ∧ layerEnv sizeU 3 = 1 / 1000 ∧
    (∀ P : ℕ → ℝ, (∀ k, 0 ≤ P k) → ∑ k ∈ Finset.range 4, P k = 1 →
      (∀ k, 1 ≤ k → k ≤ 3 → layerTail P 3 k ≤ sizeU k) → ∑ k ∈ Finset.range 4, P k * k ≤ 21 / 1000) ∧
    (∃ P : ℕ → ℝ, (∀ k, 0 ≤ P k) ∧ ∑ k ∈ Finset.range 4, P k = 1 ∧
      (∀ k, 1 ≤ k → k ≤ 3 → layerTail P 3 k ≤ sizeU k) ∧ ∑ k ∈ Finset.range 4, P k * k = 21 / 1000) := by
  sorry

/-- **Two plans of equal chance (Proposition 11.11's example, examples/design_screens.out part H).** On
`{0, …, 100}`, one plan harms one person with chance `1/1000` and another harms `100` with chance `1/1000`. Both have
`Pr(Y ≥ 1) = 1/1000`; `Pr(Y ≥ 10)` is `0` for the first and `1/1000` for the second; and the expected number reached
is `1/1000` against `1/10`. -/
theorem worked_size_plans :
    let P1 : ℕ → ℝ := fun j => (if j = 0 then 999 / 1000 else 0) + (if j = 1 then 1 / 1000 else 0)
    let P2 : ℕ → ℝ := fun j => (if j = 0 then 999 / 1000 else 0) + (if j = 100 then 1 / 1000 else 0)
    layerTail P1 100 1 = 1 / 1000 ∧ layerTail P2 100 1 = 1 / 1000 ∧
    layerTail P1 100 10 = 0 ∧ layerTail P2 100 10 = 1 / 1000 ∧
    ∑ k ∈ Finset.range 101, P1 k * k = 1 / 1000 ∧ ∑ k ∈ Finset.range 101, P2 k * k = 1 / 10 := by
  sorry

/-! ### "The size of a harm": two losses to one person -/

/-- An outcome of the two-period example: the fair draw `b` (which person), and whether a loss occurs in period 1 and
in period 2. -/
abbrev RepOut := Bool × Bool × Bool

/-- Its chance: the draw is fair, and each period has a loss with chance `1/100`, independently. -/
noncomputable def repW (o : RepOut) : ℝ :=
  1 / 2 * (if o.2.1 then 1 / 100 else 99 / 100) * (if o.2.2 then 1 / 100 else 99 / 100)

/-- The chance of an event of the two-period example. -/
noncomputable def repProb (E : RepOut → Prop) [DecidablePred E] : ℝ := ∑ o, if E o then repW o else 0

/-- **Two losses to one person ("The size of a harm", examples/repeat_burden.out).** Two people share two periods,
each with chance `1/100` of one loss, independently. Policy R gives person `b` (a fair draw) period 1 and the other
person period 2; policy F gives both periods to person `b`. The chances sum to `1`. Under both: the chance of a loss in
each period is `1/100` and of at least one loss `199/10000` (`0.0199`), and each person's chance of a loss in each
period is `1/200`. Without R's draw (person `false` always takes period 1) that person's chances are `1/100` and `0`.
Only F gives one person two losses: some person has two with chance `1/10000` (100 per million), a given person with
chance `1/20000` (50 per million); under R both chances are `0`. -/
theorem worked_repeat :
    repProb (fun _ => True) = 1 ∧
    repProb (fun o => o.2.1 = true) = 1 / 100 ∧ repProb (fun o => o.2.2 = true) = 1 / 100 ∧
    repProb (fun o => o.2.1 = true ∨ o.2.2 = true) = 199 / 10000 ∧
    -- policy R: period 1 to person b, period 2 to person !b
    (∀ i : Bool, repProb (fun o => o.1 = i ∧ o.2.1 = true) = 1 / 200 ∧
      repProb (fun o => (!o.1) = i ∧ o.2.2 = true) = 1 / 200) ∧
    -- policy F: both periods to person b
    (∀ i : Bool, repProb (fun o => o.1 = i ∧ o.2.1 = true) = 1 / 200 ∧
      repProb (fun o => o.1 = i ∧ o.2.2 = true) = 1 / 200) ∧
    -- R without its draw: person false takes period 1, person true period 2
    repProb (fun o => o.2.1 = true) = 1 / 100 ∧ repProb (fun _ => False) = 0 ∧
    -- two losses to one person: under R the owners of the two periods differ
    repProb (fun o => ∃ i : Bool, o.1 = i ∧ (!o.1) = i ∧ o.2.1 = true ∧ o.2.2 = true) = 0 ∧
    repProb (fun o => o.2.1 = true ∧ o.2.2 = true) = 1 / 10000 ∧
    (∀ i : Bool, repProb (fun o => o.1 = i ∧ o.2.1 = true ∧ o.2.2 = true) = 1 / 20000) := by
  sorry

end Design

end Veil.Stock2
