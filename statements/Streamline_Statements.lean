/-
veil: the paper's statements without the premises their proofs do not use (the edits of 5 December 2026 that drop
a premise or mark it optional: Propositions 7.1, 7.14, 9.9, 10.8(a), 11.7, 14.1 and 14.6, the proof of 14.2(b), 14.10;
with 14.13, which inherits 14.1's premises, S5.5(3), and S4.1 without the premise that the allotment binds).
STATEMENTS, 5 December 2026.
Every proof here is `sorry`. The proof file `Veil/Streamline.lean` repeats every definition and statement word for word.
Its helper lemmas are not stated here.
This file was made from the proof file by replacing each proof with `sorry`.
No earlier statement is changed. Each theorem here is an earlier theorem of the package with a premise left out, named
`<earlier name>_no_<premise>`; where the paper's statement as it now reads is stronger still, it is stated too. Most are
derived from the earlier theorem: by a case split on the sign of the dropped quantity, by applying it at a value that
meets the premise, or by deriving the premise from the others. Where the earlier proof never used the premise and no
derivation is shorter, the earlier proof is repeated without it.
-/

import Mathlib
import Veil.Authorization
import Veil.Horizon
import Veil.Defenses
import Veil.Removal
import Veil.PanelsII
import Veil.MeasuredII
import Veil.Spillover
import Veil.Turnover
import Veil.Survival
import Veil.ThreeLinesII
import Veil.Panels3
import Veil.Final
import Veil.Tiers

open scoped BigOperators

namespace Veil.Streamline

/-! ## Proposition 7.1: the least number of authorizers, for every `s < 1` -/

/-- **Proposition 7.1 without `0 ≤ s`** (`Veil.least_authorizers_iff` without `hs0`). With `s < 1`, a pass chance
`ρ ∈ (0, 1)` and a target `ι` above `s`, `k` authorizers keep `s + (1 − s)ρ^k` within `ι` exactly when
`k ≥ log((ι − s)/(1 − s))/log ρ`: the equivalence holds for every real `s < 1`. -/
theorem least_authorizers_iff_no_hs0 (s ρ ι : ℝ) (hs1 : s < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hι : s < ι) (k : ℕ) :
    s + (1 - s) * ρ ^ k ≤ ι ↔ Real.log ((ι - s) / (1 - s)) / Real.log ρ ≤ k := by
  sorry

/-! ## Proposition 7.14: the converse, for every `η` -/

section Bypass

variable {α : Type} [Fintype α]

/-- **Proposition 7.14, the converse, without `0 ≤ η`** (`Veil.PanelsII.never_found_ge` without `hη0`). If no use
is ever found and each round of use harms with chance at least `η ≤ 1` given the past, the use harms within `T`
rounds with chance at least `1 − (1 − η)^T`; for `η < 0` the bound is at most `0`. -/
theorem never_found_ge_no_hη0 (law : List α → α → ℝ) (harm : List α → α → Bool) (η : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hη1 : η ≤ 1)
    (hfloor : ∀ h, Veil.raceReach law h → η ≤ Veil.raceHarmNext law harm h) :
    ∀ T h, Veil.raceReach law h → 1 - (1 - η) ^ T ≤ Veil.raceHarm law harm (fun _ _ => false) T h := by
  sorry

/-- **Proposition 7.14, the converse, as the paper now states it: for every real `η`.** If no use is ever found and
each round of use harms with chance at least `η` given the past, the use harms within `T` rounds with chance at least
`1 − (1 − η)^T`. Neither `η ≥ 0` nor `η ≤ 1` is assumed: at a reachable history the floor gives `η ≤ 1`. -/
theorem never_found_ge_every_eta (law : List α → α → ℝ) (harm : List α → α → Bool) (η : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1)
    (hfloor : ∀ h, Veil.raceReach law h → η ≤ Veil.raceHarmNext law harm h) :
    ∀ T h, Veil.raceReach law h → 1 - (1 - η) ^ T ≤ Veil.raceHarm law harm (fun _ _ => false) T h := by
  sorry

end Bypass

/-! ## Proposition 9.9: the floor and the exit, without `p̄_c ≥ 0` -/

/-- **Proposition 9.9 without `p̄_c ≥ 0` and `G_c ≥ 0`** (`Veil.floor_rule` without `hpcb0` and `hGc0`). Chances are
nonnegative with `pw + pc ≤ 1`. Every route open to the party has `pw ≤ pwbar`, `G ≤ Gbar`, `pcbar ≤ pc` and keeps
`Gc ≤ Gcbar` when caught; a caught route loses `L ≥ bmin`; the honest value is `A ≥ X` and a route that fails unseen
leaves `F ≤ A`; and `Gcbar ≤ bmin + X`. If `pwbar·(Gbar − X) ≤ pcbar·(bmin + X − Gcbar)`, no route is worth more than
the honest one. -/
theorem floor_rule_no_hpcb0 (pw pc G Gc F L X A bmin pwbar Gbar pcbar Gcbar : ℝ)
    (hpw : 0 ≤ pw) (hpc : 0 ≤ pc) (hs : pw + pc ≤ 1)
    (hpwb : pw ≤ pwbar) (hG : G ≤ Gbar) (hpcb : pcbar ≤ pc)
    (hGc : Gc ≤ Gcbar) (hF : F ≤ A) (hXA : X ≤ A) (hL : bmin ≤ L)
    (hGcb : Gcbar ≤ bmin + X)
    (hrule : pwbar * (Gbar - X) ≤ pcbar * (bmin + X - Gcbar)) :
    pw * G + pc * Gc + (1 - pw - pc) * F - pc * L ≤ A := by
  sorry

/-! ## Proposition 10.8(a): the floor, for every real `q` -/

/-- **Proposition 10.8(a), the floor, without `0 ≤ q`** (`Veil.survival_floor` without `hq0`; the same statement as
`Veil.survival_floor_weak`). If `S 0 ≤ 1` and `S (t + 1) ≤ (1 − q)·S t` with `q ≤ 1`, then `S t ≤ (1 − q)^t`. The
premise `q ≤ 1` stays: without it the statement is false (`Veil.StreamlineControls.survival_floor_needs_q_le_one`). -/
theorem survival_floor_no_hq0 (S : ℕ → ℝ) (q : ℝ) (hq1 : q ≤ 1) (hS0 : S 0 ≤ 1)
    (hstep : ∀ t, S (t + 1) ≤ (1 - q) * S t) (t : ℕ) :
    S t ≤ (1 - q) ^ t := by
  sorry

/-- **A floor given the past bounds survival, without `0 ≤ q t`** (`Veil.Turnover.floor_survival` without `hq0`).
If the chance of the event in the next round is at least `q t ≤ 1` at every reachable history of length `t` free of
the event, the chance that it does not occur within `T` rounds is at most `∏_{t<T} (1 − q t)`. Derived from the
earlier theorem at the floor `max (q t) 0`. -/
theorem floor_survival_no_hq0 {β : Type} [Fintype β] (P : Veil.Process β) (ev : List β → β → Bool) (q : ℕ → ℝ)
    (hq1 : ∀ t, q t ≤ 1)
    (hfloor : ∀ h, Veil.Reach P h → Veil.Turnover.Free ev h → q h.length ≤ Veil.harmNext P ev h) (T : ℕ) :
    1 - Veil.harmWithin P ev T [] ≤ ∏ t ∈ Finset.range T, (1 - q t) := by
  sorry

section General

open MeasureTheory

/-- **Proposition 10.8(a) on a general probability space, without `0 < q`** (the bound of
`Veil.ThreeLinesII.harm_floor_const` without `hq0`). If the chance of a harm in round `t` given the history is at
least `q ≤ 1` almost surely on the event that the first `t` rounds are free of harm, a harm within `t` rounds has
chance at least `1 − (1 − q)^t`, for every real `q ≤ 1`; only the limit (one) needs `q > 0`. -/
theorem harm_floor_const_no_hq0 {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m0) (G : ℕ → Set Ω) (hG : ∀ t, MeasurableSet[ℱ (t + 1)] (G t)) (q : ℝ)
    (hq1 : q ≤ 1)
    (hfloor : ∀ t, ∀ᵐ ω ∂μ, ω ∈ Veil.ThreeLinesII.Free G t → q ≤ Veil.ThreeLinesII.hazard μ ℱ G t ω) (t : ℕ) :
    1 - (1 - q) ^ t ≤ μ.real (Veil.ThreeLinesII.Free G t)ᶜ := by
  sorry

end General

/-! ## Proposition 11.7: `U` bounds a weighted sum of chances, so `U ≥ 0` -/

/-- **The largest `q` exists (Proposition 11.7, part 1), with `U ≥ 0` derived** (`Veil.Final.window_sharp_max_exists`
with `hU : 0 ≤ U` replaced by the paper's premise that `U` bounds `Σ_s ω s · p₀ s` for a path `p₀ ≥ 0`). -/
theorem window_sharp_max_exists_of_bound (p₀ : ℤ → ℝ) (d U : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ) (hd : 0 ≤ d)
    (hp₀ : ∀ s ∈ S, 0 ≤ p₀ s) (hω : ∀ s ∈ S, 0 ≤ ω s) (hS : ∀ s ∈ S, s ≤ t)
    (hU : ∑ s ∈ S, ω s * p₀ s ≤ U) :
    ∃ qs, IsGreatest {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ Veil.Final.windowPhi d t S ω q ≤ U} qs ∧
      (∀ q, 0 ≤ q → q ≤ qs → Veil.Final.windowPhi d t S ω q ≤ U) ∧
      ∀ p : ℤ → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) → (∀ s, p (s + 1) ≤ p s + d) →
        ∑ s ∈ S, ω s * p s ≤ U → p (t + 1) ≤ qs := by
  sorry

/-- **The simple bound and when it is sharp (Proposition 11.7, part 2), with `U ≥ 0` derived**
(`Veil.Final.window_simple_eq_iff` with `hU : 0 ≤ U` replaced by the premise that `U` bounds `Σ_s ω s · p₀ s` for a
path `p₀ ≥ 0`). -/
theorem window_simple_eq_iff_of_bound (p₀ : ℤ → ℝ) (d U qs : ℝ) (t : ℤ) (S : Finset ℤ) (ω : ℤ → ℝ) (hd : 0 ≤ d)
    (hp₀ : ∀ s ∈ S, 0 ≤ p₀ s) (hω : ∀ s ∈ S, 0 ≤ ω s) (hω1 : ∑ s ∈ S, ω s = 1) (hS : ∀ s ∈ S, s ≤ t)
    (hU : ∑ s ∈ S, ω s * p₀ s ≤ U)
    (hb : U + d * ∑ s ∈ S, ω s * ((t + 1 - s : ℤ) : ℝ) ≤ 1)
    (hqs : IsGreatest {q : ℝ | 0 ≤ q ∧ q ≤ 1 ∧ Veil.Final.windowPhi d t S ω q ≤ U} qs) :
    (∀ q, Veil.Final.windowPhi d t S ω q ≤ U → q ≤ U + d * ∑ s ∈ S, ω s * ((t + 1 - s : ℤ) : ℝ)) ∧
    (qs = U + d * ∑ s ∈ S, ω s * ((t + 1 - s : ℤ) : ℝ) ↔
      ∀ s ∈ S, 0 < ω s → d * ((t + 1 - s : ℤ) : ℝ) ≤ U + d * ∑ s' ∈ S, ω s' * ((t + 1 - s' : ℤ) : ℝ)) := by
  sorry

/-! ## Proposition 14.1: review under a flood, for every real `T`, without `c j ≥ 0` -/

/-- **Review's backlog under a flood, without `T ≥ 0`** (`Veil.backlog_le` without `hT`). Under the premises of
`Veil.backlog_le` with any real delay `T`, the backlog never exceeds `Y0 + Y1·T`. -/
theorem backlog_le_no_hT (a c Q : ℕ → ℝ) (Y0 Y1 Ω T : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hY1 : 0 ≤ Y1) (hΩ : Y1 ≤ Ω) :
    ∀ t, Q t ≤ Y0 + Y1 * T := by
  sorry

/-- **How long work waits, without `c j ≥ 0`, `0 ≤ Y1` and `T ≥ 0`** (`Veil.wait_le` without `hc`, `hY1` and `hT`).
With admitted work never negative, `Ω > 0` and `Y1 ≤ Ω`, by every round `t ≥ u + 1 + T + Y0/Ω` review has completed
at least all the work admitted in rounds `0, …, u`, for any real delay `T`. -/
theorem wait_le_no_hc_hY1_hT (a c Q : ℕ → ℝ) (Y0 Y1 Ω T : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j) (ha : ∀ j, 0 ≤ a j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hΩ0 : 0 < Ω) (hΩ : Y1 ≤ Ω) :
    ∀ u t : ℕ, (u : ℝ) + 1 + T + Y0 / Ω ≤ t →
      ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  sorry

/-- **Proposition 14.1 as the paper now states it.** Rounds `j = 0, 1, …`; the backlog starts at `0`, moves by
`Q (j + 1) = Q j + a j − c j` and is never negative; the work admitted in a round is never negative; work admitted
over `s, …, t − 1` is at most `Y0 + Y1·(t − s)`; review, over every stretch that starts with nothing waiting and
throughout which work waits, completes at least `Ω·max(0, t − s − T)` with `Ω > 0` and any real delay `T`; and
`0 ≤ Y1 ≤ Ω`. Then the backlog never exceeds `Y0 + Y1·T`, and by every round `t ≥ u + 1 + T + Y0/Ω` review has
completed all the work admitted in rounds `0, …, u`. Work completed in a round is not assumed nonnegative. -/
theorem review_under_flood (a c Q : ℕ → ℝ) (Y0 Y1 Ω T : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j) (ha : ∀ j, 0 ≤ a j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hΩ0 : 0 < Ω) (hY1 : 0 ≤ Y1) (hΩ : Y1 ≤ Ω) :
    (∀ t, Q t ≤ Y0 + Y1 * T) ∧
      ∀ u t : ℕ, (u : ℝ) + 1 + T + Y0 / Ω ≤ t →
        ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  sorry

/-- **Proposition 14.13 under the premises of Proposition 14.1 as it now reads** (`Veil.Panels3.pre_decides_before`
without `hc`, `hY1` and `hT`). With work taken first in, first out, let a request be admitted in round `u` and let
its effect become irreversible at time `u + 1 + τ`. If `⌈T + Y₀/Ω⌉ < τ`, review has completed all the work admitted
up to round `u` by a round `t < u + 1 + τ`. -/
theorem pre_decides_before_no_hc_hY1_hT (a c Q : ℕ → ℝ) (Y0 Y1 Ω T : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j) (ha : ∀ j, 0 ≤ a j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hΩ0 : 0 < Ω) (hΩ : Y1 ≤ Ω) (u τ : ℕ)
    (hτ : ⌈T + Y0 / Ω⌉₊ < τ) :
    ∃ t : ℕ, t < u + 1 + τ ∧ ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  sorry

/-! ## Proposition 14.2(b): `Top_m(x − y) ≤ Top_m(x) − Bot_m(y)` for `y` of any sign -/

/-- **The step of the proof of Proposition 14.2(b) without `y ≥ 0`** (`Veil.Spillover.topSum_sub_le` without `hy`,
and without `hm : m ≤ n`, which its proof does not use either: for `m > n` both sides are `0` by the package's
convention). Every set of `m` entries of `v − y` loses at least the `m` smallest entries of `y`, whatever their signs. -/
theorem topSum_sub_le_no_hy {n : ℕ} (m : ℕ) (v y : Fin n → ℝ) :
    Veil.Spillover.topSum m (v - y) ≤ Veil.Spillover.topSum m v - Veil.Spillover.botSum m y := by
  sorry

/-! ## Proposition 14.6: plants for judges, for every `p < 1` -/

/-- **Proposition 14.6 without `0 < p`** (`Veil.plants_iff` without `hp0`). For `p < 1`, `0 ≤ r < 1`, `g, e ≥ 0` and
`e < L`, the correct decision is strictly better exactly when `p > (g + e)/((g + e) + (1 − r)(L − e))`. (`hp0` and
`hr0` cannot both be dropped: `Veil.StreamlineControls.plants_iff_needs_p_pos_or_r_nonneg`.) -/
theorem plants_iff_no_hp0 (p r g e L : ℝ) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hg : 0 ≤ g) (he : 0 ≤ e) (heL : e < L) :
    (1 - Veil.plantPosterior p r) * g - Veil.plantPosterior p r * L < -e ↔
      (g + e) / ((g + e) + (1 - r) * (L - e)) < p := by
  sorry

/-! ## Proposition 14.10: the share that counts, for any `r < 1`, `g`, `y < L` -/

/-- **Proposition 14.10 without `0 ≤ r`, `0 ≤ g` and `0 ≤ y`** (`Veil.Panels3.share_counts_iff` without `_hr0`, `_hg`
and `_hy`). For `0 < p < 1`, `r < 1`, `oP, oR > 0` and `y < L`, with `g` and `y` any reals, a judge that weighs by
expected value decides correctly on an opportunity it does not recognize as planted exactly when
`(p/(1 − p))·(oP/oR) > (g + y)/((1 − r)(L − y))`. -/
theorem share_counts_iff_no_hr0_hg_hy (p r oP oR g y L : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hr1 : r < 1)
    (hP : 0 < oP) (hR : 0 < oR) (hyL : y < L) :
    (1 - Veil.Panels3.oppPosterior p r oP oR) * g - Veil.Panels3.oppPosterior p r oP oR * L < -y ↔
      (g + y) / ((1 - r) * (L - y)) < p / (1 - p) * (oP / oR) := by
  sorry

/-! ## Proposition S5.5(3): the rate bounds access by nothing, for every `r ≤ 1` -/

/-- **Proposition S5.5(3), first sentence, without `0 < r`** (`Veil.MeasuredII.rate_bounds_access_by_nothing` without
`hr0`). For every rate `r ≤ 1` (so every `r ∈ [0, 1]`) and every `ε > 0` some counts `S ≤ A ≤ N` of people have the
rate `S/A = 1`, at least `r`, and access `S/N < ε`. Derived from the earlier theorem at `r = 1`. -/
theorem rate_bounds_access_by_nothing_no_hr0 (r ε : ℝ) (hr1 : r ≤ 1) (hε : 0 < ε) :
    ∃ N A S : ℕ, S ≤ A ∧ A ≤ N ∧ 0 < A ∧ (S : ℝ) / A = 1 ∧ r ≤ (S : ℝ) / A ∧ (S : ℝ) / N < ε := by
  sorry

/-! ## Proposition S4.1: three tiers, without the premise that the allotment binds -/

section Tiers

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition S4.1 without `a < hazard D`** (`Veil.Tiers.three_tiers` without `hbind`). The other premises imply
that the allotment binds: if serving every demand in full were feasible, `D` itself would be a feasible allocation
whose objective at the level `φ` exceeds that of `e` (some party has `e p < D p`, since `φ` is the greatest floor of
`e`), against the optimality of `e`. The conclusion is that of `Veil.Tiers.three_tiers`. -/
theorem three_tiers_no_hbind (m : ℕ) (c a ϖ α φ : ℝ) (u D e : ι → ℝ) (hc : 0 < c) (hu : ∀ p, 0 ≤ u p)
    (hm0 : 0 < m) (hm : m ≤ Fintype.card ι) (hD : ∀ p, 0 ≤ D p) (hϖ0 : 0 ≤ ϖ) (hϖ1 : ϖ < 1)
    (hα : α = (1 - ϖ) / Fintype.card ι)
    (he0 : ∀ p, 0 ≤ e p) (heD : ∀ p, e p ≤ D p) (he : Veil.hazard m c u e ≤ a)
    (hφ : IsGreatest {ψ : ℝ | ∀ p, min (D p) ψ ≤ e p} φ)
    (hopt : ∀ e' : ι → ℝ, (∀ p, 0 ≤ e' p) → (∀ p, e' p ≤ D p) → Veil.hazard m c u e' ≤ a →
      ∀ ψ : ℝ, (∀ p, min (D p) ψ ≤ e' p) → ϖ * ψ + α * ∑ p, e' p ≤ ϖ * φ + α * ∑ p, e p) :
    ∃ lam t₂ v : ℝ, 0 < lam ∧ t₂ = α / lam ∧ Veil.Tiers.IsMth m e v ∧
      (∀ p, t₂ < u p → e p = min (D p) φ) ∧
      (∀ p, t₂ - c < u p → u p < t₂ → e p = min (D p) (max φ v)) ∧
      (∀ p, u p < t₂ - c → e p = D p) ∧
      (0 < φ → φ < v →
        ϖ + α * ((Finset.univ.filter (fun p => t₂ < u p ∧ φ < D p)).card : ℝ) =
          lam * ∑ p ∈ Finset.univ.filter (fun p => t₂ < u p ∧ φ < D p), u p) := by
  sorry

end Tiers

end Veil.Streamline
