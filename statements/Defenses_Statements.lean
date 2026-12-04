/-
veil: attacks through the defenses. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Defenses.lean` repeats every definition and statement word for word.
Five groups. Review under a flood: a backlog that grows by what is filed and shrinks by what review completes, with
filings bounded by a burst and a rate and review that, once work waits, completes at a rate after a delay. Planted
cases that make a judge moved by loss decide correctly. A successor's inputs, and the chance it is compromised.
Outcomes that need several roles drawn at random. Gambles near the end of a party's work, and the rules that remove
them, with the party's exit as the honest abort. Chances are real numbers; expectations are written out as finite
sums; no probability theory is formalized.
-/
import Mathlib

open scoped BigOperators

namespace Veil

noncomputable section

/-- **Review's backlog under a flood (D1).** Rounds `j = 0, 1, …`; `a j` is the work admitted in round `j` and `c j`
what review completes in it; the backlog `Q` starts at `0`, moves by `Q (j + 1) = Q j + a j − c j` and is never
negative. Work admitted over the rounds `s, …, t − 1` is at most `Y0 + Y1·(t − s)` (a burst and a rate: with a quota
per controlling party, `Y0` and `Y1` add the honest parties' work to the adversary's units at their quotas). Review,
over the rounds `s, …, t − 1` of any period that starts with nothing waiting (`Q s = 0`) and throughout which work waits
(`Q j > 0` for `s < j ≤ t`), completes at least `Ω·max(0, t − s − T)`. If `0 ≤ Y1 ≤ Ω` and `T ≥ 0`, the backlog never
exceeds `Y0 + Y1·T`. -/
theorem backlog_le (a c Q : ℕ → ℝ) (Y0 Y1 Ω T : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hY1 : 0 ≤ Y1) (hΩ : Y1 ≤ Ω) (hT : 0 ≤ T) :
    ∀ t, Q t ≤ Y0 + Y1 * T := by
  sorry

/-- **How long work waits (D1).** Under the premises of `backlog_le`, with admitted work and review never negative and
`Ω > 0`: by every
round `t ≥ u + 1 + T + Y0/Ω`, review has completed at least all the work admitted in rounds `0, …, u`. Taken first in
first out, the work admitted in round `u` is then done. -/
theorem wait_le (a c Q : ℕ → ℝ) (Y0 Y1 Ω T : ℝ)
    (hQ0 : Q 0 = 0) (hQ : ∀ j, Q (j + 1) = Q j + a j - c j) (hQnn : ∀ j, 0 ≤ Q j) (ha : ∀ j, 0 ≤ a j)
    (hc : ∀ j, 0 ≤ c j)
    (harr : ∀ s t, s ≤ t → ∑ j ∈ Finset.Ico s t, a j ≤ Y0 + Y1 * ((t : ℝ) - s))
    (hserv : ∀ s t, s ≤ t → Q s = 0 → (∀ j, s < j → j ≤ t → 0 < Q j) →
      Ω * max 0 (((t : ℝ) - s) - T) ≤ ∑ j ∈ Finset.Ico s t, c j)
    (hΩ0 : 0 < Ω) (hY1 : 0 ≤ Y1) (hΩ : Y1 ≤ Ω) (hT : 0 ≤ T) :
    ∀ u t : ℕ, (u : ℝ) + 1 + T + Y0 / Ω ≤ t →
      ∑ j ∈ Finset.range (u + 1), a j ≤ ∑ j ∈ Finset.range t, c j := by
  sorry

/-- The chance that an occasion a judge does not recognize as planted is planted: a share `p` of occasions are
planted, and the judge recognizes a planted one with chance `r`. -/
def plantPosterior (p r : ℝ) : ℝ := p * (1 - r) / (p * (1 - r) + (1 - p))

/-- **Planted cases make a judge moved by loss decide correctly (D2).** A wrong decision gains the judge `g` unless
the occasion is planted, when it costs it `L`; a correct one costs it `e`. On an occasion it does not recognize, with
`π = plantPosterior p r`, the wrong decision is worth `(1 − π)g − πL` and the correct one `−e`. For `0 < p < 1`,
`0 ≤ r < 1`, `g, e ≥ 0` and `e < L`, the correct decision is strictly better exactly when
`p > (g + e)/((g + e) + (1 − r)(L − e))`. -/
theorem plants_iff (p r g e L : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hg : 0 ≤ g) (he : 0 ≤ e) (heL : e < L) :
    (1 - plantPosterior p r) * g - plantPosterior p r * L < -e ↔
      (g + e) / ((g + e) + (1 - r) * (L - e)) < p := by
  sorry

/-- **And no share of plants works when the judge recognizes every plant or a correct decision costs it at least what
a planted mistake does (D2).** -/
theorem plants_none (p r g e L : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hcase : r = 1 ∨ L ≤ e) (hg : 0 ≤ g) (he : 0 ≤ e) (hL : 0 ≤ L) :
    ¬ ((1 - plantPosterior p r) * g - plantPosterior p r * L < -e) := by
  sorry

/-- **A successor's inputs (D3).** Outcomes `ω` of a finite space have chances `P ω ≥ 0`; `X ω` is the number of bad
input units that survive screening and reach the successor, and `K ω` says that it is compromised. If it is
compromised and at most `nε` bad units reach it with chance at most `ε` (a joint chance), it is compromised with chance
at most `ε + E[X]/(nε + 1)`. -/
theorem inputs_compromise {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (X : Ω → ℕ) (K : Ω → Prop) [DecidablePred K]
    (hP : ∀ ω, 0 ≤ P ω) (nε : ℕ) (ε : ℝ)
    (hK : ∑ ω, (if K ω ∧ X ω ≤ nε then P ω else 0) ≤ ε) :
    ∑ ω, (if K ω then P ω else 0) ≤ ε + (∑ ω, P ω * (X ω : ℝ)) / (nε + 1) := by
  sorry

/-- **The share of a successor's inputs (D3).** A successor is built from `M > 0` units of input; the adversary's
units supply at most `m·q·M` of them and newcomers at most `ψ·M`; screening lets a bad unit through with chance at most
`1 − d`, with `d < 1`. If `m·q + ψ ≤ ε₂·n/((1 − d)·M)` (`n > 0` standing for `nε + 1`), the mean number of bad
units that survive, at most `(1 − d)(m·q·M + ψ·M)`, divided by `n` is at most `ε₂`. -/
theorem inputs_share (m q ψ M d n ε₂ : ℝ) (hM : 0 < M) (hd : d < 1) (hn : 0 < n)
    (h : m * q + ψ ≤ ε₂ * n / ((1 - d) * M)) :
    (1 - d) * (m * q * M + ψ * M) / n ≤ ε₂ := by
  sorry

/-- **Outcomes that need several roles (D4).** If an outcome needs authorizations from `k` distinct roles drawn
uniformly without replacement among `N > 0`, and a coalition holds `S ≤ N` of them, it completes the outcome alone with
chance `C(S, k)/C(N, k)`, which is at most `(S/N)^k`. -/
theorem composite_le (S N k : ℕ) (hS : S ≤ N) (hN : 0 < N) :
    ((S.choose k : ℝ) / (N.choose k)) ≤ ((S : ℝ) / N) ^ k := by
  sorry

/-- **When a gamble beats honesty (D5).** Values are measured relative to keeping `Z`, what the party can still lose
(its deposit while forfeitable, and its later service). A rule-breaking route succeeds unseen with chance `pw` and
pays `G`; is caught with chance `pc`, losing `min P Z` (the loss `P` the act deserves, limited to `Z`); otherwise
fails unseen and leaves `F`. The honest route is worth `A`. The route is worth more exactly when
`pc·min P Z < pw·G + (1 − pw − pc)·F − A`. -/
theorem gamble_iff (pw pc G F A Z P : ℝ) :
    A + Z < pw * (G + Z) + (1 - pw - pc) * (F + Z) + pc * (Z - min P Z) ↔
      pc * min P Z < pw * G + (1 - pw - pc) * F - A := by
  sorry

/-- **The gamble wins in the last rounds (D5).** With `Z = b + v·n`, a deposit `b` and `n` later rounds of service
worth `v > 0` each, `pc > 0` and the deserved loss at least `Z`, the route (with `Ψ = pw·G + (1 − pw − pc)·F − A`)
wins exactly when `n < (Ψ/pc − b)/v`. -/
theorem last_rounds_iff (pc v b Ψ : ℝ) (n : ℕ) (hpc : 0 < pc) (hv : 0 < v) :
    pc * (b + v * n) < Ψ ↔ (n : ℝ) < (Ψ / pc - b) / v := by
  sorry

/-- **The floor removes the region (D5).** Chances are nonnegative with `pw + pc ≤ 1`. Every route open to the party
has `pw ≤ pwbar`, `G ≤ Gbar`, `pcbar ≤ pc` (`pcbar ≥ 0`) and keeps `0 ≤ Gc ≤ Gcbar` when caught; a caught route
loses `L ≥ bmin`, the floor of the deposit locked through the window; the exit pays `X` and stays reachable, so the
honest value is `A ≥ X` and a route that fails unseen leaves `F ≤ A`; and `Gcbar ≤ bmin + X`. If
`pwbar·(Gbar − X) ≤ pcbar·(bmin + X − Gcbar)`, no route is worth more than the honest one. -/
theorem floor_rule (pw pc G Gc F L X A bmin pwbar Gbar pcbar Gcbar : ℝ)
    (hpw : 0 ≤ pw) (hpc : 0 ≤ pc) (hs : pw + pc ≤ 1)
    (hpwb : pw ≤ pwbar) (hG : G ≤ Gbar) (hpcb : pcbar ≤ pc) (hpcb0 : 0 ≤ pcbar)
    (hGc0 : 0 ≤ Gc) (hGc : Gc ≤ Gcbar) (hF : F ≤ A) (hXA : X ≤ A) (hL : bmin ≤ L)
    (hGcb : Gcbar ≤ bmin + X)
    (hrule : pwbar * (Gbar - X) ≤ pcbar * (bmin + X - Gcbar)) :
    pw * G + pc * Gc + (1 - pw - pc) * F - pc * L ≤ A := by
  sorry

/-- **What the exit may pay (D5).** On a task that honest work completes with chance `ph > 0`, at cost `ch`, paying
`Yh`, with the exit still open after an honest failure, honest work is worth at least an immediate exit paying `X`
exactly when `X ≤ Yh − ch/ph`. -/
theorem exit_pay_le (ph ch Yh X : ℝ) (hph : 0 < ph) :
    X ≤ ph * Yh + (1 - ph) * X - ch ↔ X ≤ Yh - ch / ph := by
  sorry

end

end Veil
