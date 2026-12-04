/-
veil: what the guarantee rests on (Section 11). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Limits.lean` repeats every definition and statement word for word.
Contents: removal selects the kinds of attempt checks catch least; the arithmetic of the lower bound on trials (the
bound itself, Kaufmann, Cappé and Garivier 2016, Lemma 1, is cited and not stated); the potency cap; harm that happens
once (the certifying procedure seen through the law of the number of units after which it certifies); what the round
grants a coalition and the charge that follows cumulative exposure; the screening example; the participation game.
-/
import Mathlib

open scoped BigOperators

namespace Veil.Limits

noncomputable section

/-- **Removal selects.** Kinds of attempt `i` make up the weights `w i ≥ 0` of what remains and are caught each round
with chance `c i`. One round of removal leaves the weights `w i·(1 − c i)`, and the average detection among what remains
does not rise: `Σ w(1 − c)c / Σ w(1 − c) ≤ Σ w c / Σ w`. -/
theorem removal_selects {κ : Type} [Fintype κ] (w c : κ → ℝ) (hw : ∀ i, 0 ≤ w i) (hW : 0 < ∑ i, w i)
    (hR : 0 < ∑ i, w i * (1 - c i)) :
    (∑ i, w i * (1 - c i) * c i) / (∑ i, w i * (1 - c i)) ≤ (∑ i, w i * c i) / (∑ i, w i) := by
  sorry

/-- **Removal selects, worked.** Two kinds caught with chance `4/5` and `1/10`, starting at `9/10` and `1/10` of
attempts: average detection `0.73` at first, `0.57` after one round of removal and `0.32` after two, when the poorly
caught kind is `9/13` of what remains. -/
theorem worked_removal_selects :
    (9 / 10 : ℝ) * (4 / 5) + 1 / 10 * (1 / 10) = 73 / 100 ∧
      |((9 / 10 : ℝ) * (1 / 5) * (4 / 5) + 1 / 10 * (9 / 10) * (1 / 10)) / (9 / 10 * (1 / 5) + 1 / 10 * (9 / 10)) -
          57 / 100| ≤ 1 / 200 ∧
      |((9 / 10 : ℝ) * (1 / 5) ^ 2 * (4 / 5) + 1 / 10 * (9 / 10) ^ 2 * (1 / 10)) /
          (9 / 10 * (1 / 5) ^ 2 + 1 / 10 * (9 / 10) ^ 2) - 32 / 100| ≤ 1 / 200 ∧
      (1 / 10 : ℝ) * (9 / 10) ^ 2 / (9 / 10 * (1 / 5) ^ 2 + 1 / 10 * (9 / 10) ^ 2) = 9 / 13 := by
  sorry

/-- The relative entropy of a coin of bias `a` to one of bias `b` (natural logarithms). -/
def kl (a b : ℝ) : ℝ := a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

/-- **How fast a small chance is certified, worked.** With no event in `n` trials the bound of Section 7 certifies below
`x` once `n ≥ ln(1/δ_s)/(−ln(1 − x))`. The cited lower bound `d(0.9, δ_s)/d(p, x)`, at `δ_s = 1/6000`, is `4,851.4` for
`p = 1/200`, `x = 1/100`; `143,598.6` for `p = 9/1000`, `x = 1/100`; and `112,208.3` for `p = 0.013616`, `x = 0.015`.
(The paper prints the bounds rounded down.) -/
theorem worked_trial_bounds :
    4851 < kl (9 / 10) (1 / 6000) / kl (1 / 200) (1 / 100) ∧ kl (9 / 10) (1 / 6000) / kl (1 / 200) (1 / 100) < 4852 ∧
      143598 < kl (9 / 10) (1 / 6000) / kl (9 / 1000) (1 / 100) ∧
        kl (9 / 10) (1 / 6000) / kl (9 / 1000) (1 / 100) < 143599 ∧
      112208 < kl (9 / 10) (1 / 6000) / kl (13616 / 1000000) (15 / 1000) ∧
        kl (9 / 10) (1 / 6000) / kl (13616 / 1000000) (15 / 1000) < 112209 := by
  sorry

/-- **The potency cap, worked.** Under the premise that one escaped attempt is a severe harm (`γ = 1`), the cap of the
round of Section 10 (two authorizers, `ῑ = 836971/25000000`, `m = 6`, records summing to `U = 90·10⁻⁷ + 10·10⁻⁵`,
allotment `9 × 10⁻⁵`) is `a/(γ·ῑ·m + U)`, which is `4.5 × 10⁻⁴`. Read as: six such systems attempt, the round is blind
with chance `s = 1/100` (then every attempt escapes), and otherwise each escapes two independent authorizers with chance
`ρ_A² = (77/500)²`, the chance that one escapes, a severe harm, is `s + (1 − s)·(1 − (1 − ρ_A²)^6)`, which is `0.14`. -/
theorem worked_potency_cap :
    |(9 / 100000 : ℝ) / (1 * (836971 / 25000000) * 6 + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5))) - 45 / 100000| ≤
        1 / 200000 ∧
      |1 / 100 + (1 - 1 / 100) * (1 - (1 - (77 / 500 : ℝ) ^ 2) ^ 6) - 14 / 100| ≤ 1 / 200 := by
  sorry

/-- **Harm that happens once.** Before a harm every history looks the same, so a procedure that sees only whether the
harm has happened and stops at the first one is described by the chances `ν n ≥ 0` that it certifies after `n` units of
exposure, which sum to `β > 0` (its chance of certifying when the true chance is `0`). If it certifies below `x` with
chance at most `δ > 0` when the chance per unit is `x` (`Σ ν n (1 − x)^n ≤ δ`), then at a true chance `p` with
`0 ≤ p ≤ x < 1`, the chance that it certifies before the harm, divided by `β`, is at most `(δ/β)^r` with
`r = ln(1 − p)/ln(1 − x)`: on the paths where it would certify, the harm comes first with chance at least `1 − (δ/β)^r`.
-/
theorem once_bound (ν : ℕ → ℝ) (β δ x p : ℝ) (hν : ∀ n, 0 ≤ ν n) (hβ : HasSum ν β) (hβ0 : 0 < β) (hδ : 0 < δ)
    (hx : x < 1) (hp0 : 0 ≤ p) (hpx : p ≤ x) (hvalid : ∑' n, ν n * (1 - x) ^ n ≤ δ) :
    (∑' n, ν n * (1 - p) ^ n) / β ≤ (δ / β) ^ (Real.log (1 - p) / Real.log (1 - x)) := by
  sorry

/-- **What a run within its own risk can certify.** Under the premises of `once_bound`, with `0 < p`, `0 < ε < 1` and
`δ < β`, if the procedure certifies before the harm with chance at least `(1 − ε)·β` (its own risk stays within `ε`),
the level it certifies is `x ≥ 1 − (1 − p)^K` with `K = ln(β/δ)/(−ln(1 − ε))`. -/
theorem once_level (ν : ℕ → ℝ) (β δ x p ε : ℝ) (hν : ∀ n, 0 ≤ ν n) (hβ : HasSum ν β) (hβ0 : 0 < β)
    (hδ : 0 < δ) (hδβ : δ < β) (hx : x < 1) (hp0 : 0 < p) (hpx : p ≤ x) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hvalid : ∑' n, ν n * (1 - x) ^ n ≤ δ) (hrisk : (1 - ε) * β ≤ ∑' n, ν n * (1 - p) ^ n) :
    1 - (1 - p) ^ (Real.log (β / δ) / (-Real.log (1 - ε))) ≤ x := by
  sorry

/-- **About `866` times the true chance.** At `δ_s = 1/6000`, `ε = 1/100` and `β = 1`, `K = ln(β/δ_s)/(−ln(1 − ε))` lies
in `(865, 866]`. -/
theorem worked_once_K :
    865 < Real.log (1 / (1 / 6000)) / (-Real.log (1 - 1 / 100)) ∧
      Real.log (1 / (1 / 6000)) / (-Real.log (1 - 1 / 100)) ≤ 866 := by
  sorry

/-- **What the round grants a coalition, worked.** At the common cap `θ* = 1125000/3873413` of Section 10, a coalition
of six holds `6·100·θ*` units of exposure over `100` rounds, which is `174`. -/
theorem worked_coalition_exposure :
    |(6 : ℝ) * 100 * (1125000 / 3873413) - 174| ≤ 1 / 2 := by
  sorry

/-- **The charge follows cumulative exposure.** Charging each round `g(E_{t+1}) − g(E_t)` spends `g(E_T) − g(E_0)` in
all; for an increasing `g`, with `E_0 ≥ 0` and a lifetime cap `Ē` on each of the coalition's `m` parties (`E_T ≤ m·Ē`),
the total is at most `g(m·Ē) − g(0)`. -/
theorem cumulative_charge (g : ℝ → ℝ) (E : ℕ → ℝ) (T m : ℕ) (Ebar : ℝ) (hg : Monotone g) (hE0 : 0 ≤ E 0)
    (hET : E T ≤ m * Ebar) :
    ∑ t ∈ Finset.range T, (g (E (t + 1)) - g (E t)) = g (E T) - g (E 0) ∧
      ∑ t ∈ Finset.range T, (g (E (t + 1)) - g (E t)) ≤ g (m * Ebar) - g 0 := by
  sorry

/-- **Screening by suspicion, worked.** If one honest request in ten looks suspicious and panels err on it ten times as
often (`10⁻³` against `10⁻⁴`), a rate measured on honest cases drawn like all requests is
`0.9·10⁻⁴ + 0.1·10⁻³ = 1.9 × 10⁻⁴`, within the charge `ε_W/J̄ = 2 × 10⁻⁴`, while the cases the adversary's seats send to
trial are found against wrongly with chance `10⁻³`, and fifty trials reach `0.05`, five times `ε_W = 1/100`. -/
theorem worked_screening :
    (9 / 10 : ℝ) * (1 / 10 ^ 4) + 1 / 10 * (1 / 10 ^ 3) = 19 / 10 ^ 5 ∧ (19 / 10 ^ 5 : ℝ) ≤ (1 / 100) / 50 ∧
      (50 : ℝ) * (1 / 10 ^ 3) = 5 / 100 ∧ (5 / 100 : ℝ) = 5 * (1 / 100) := by
  sorry

/-- A provider's payoff in the participation game: `2` for each of the two providers that adopts the safeguard, less
`3` if it adopts itself. -/
def payoff (mine other : Bool) : ℤ := 2 * ((if mine then 1 else 0) + (if other then 1 else 0)) - (if mine then 3 else 0)

/-- **Participation.** Adopting lowers a provider's own payoff by `1` whatever the other does, and both adopting leaves
each `1` better off than neither. -/
theorem participation_dilemma :
    (∀ other : Bool, payoff true other = payoff false other - 1) ∧ payoff true true = payoff false false + 1 := by
  sorry

/-- A conditional commitment: a provider adopts only if both commit. -/
def commitPayoff (mine other : Bool) : ℤ := payoff (mine && other) (mine && other)

/-- **A commitment that binds only if both commit.** With the same numbers, a provider that commits pays nothing unless
the other commits too, and then gains `1`; so committing is weakly dominant, and both committing (both adopting) is an
equilibrium. -/
theorem participation_commitment :
    (∀ other : Bool, commitPayoff false other ≤ commitPayoff true other) ∧ commitPayoff true false = 0 ∧
      commitPayoff true true = 1 ∧ (∀ dev : Bool, commitPayoff dev true ≤ commitPayoff true true) := by
  sorry

end

end Veil.Limits
