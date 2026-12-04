/-
veil: what a falling floor allows, and what a falling charge sustains (Proposition 8.1(c)). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Sustain.lean` repeats every definition and statement word for word.
Proposition 8.1 takes certified hazards `h t ≥ φ t·W t`: the floor `φ` bounds the charge from below.
`Veil.geometric_work_sustained` sums the floors of the work `L(1 − ρ)/φ₀`, "certified at exactly its floor". A lower
bound on a charge cannot show that the charge fits an allowance. This module states the two halves apart. What the floor
rules out: constant work above `L(1 − ρ)/φ₀`, with a negative control in which work at that level overspends the
allowance because its charge is above its floor. What an upper bound on the charge allows: the charge the ledger debits
for a round is `γ·ῑ·Top_m(e) + Σ_p u_p·e_p`, which under the common cap (equal exposures) is a rate `κ = γ·ῑ·m/n + ū`
per unit of work; if `κ` falls geometrically and the other charges to the allowance have a bounded sum, constant work is
sustained forever. The charge equals the floor only when `ῑ = s` and the parties' own hazards vanish, which no finite
number of authorizers reaches. `topSum` is that of `Veil.TopSum`.
-/
import Veil.TopSum

open scoped BigOperators

namespace Veil.Sustain

open Veil

/-! ## What the floor rules out -/

/-- **Proposition 8.1(c), the arithmetic at the floor.** Let the floor fall geometrically, `φ t = φ₀·ρ^t` with `φ₀ > 0`
and `0 ≤ ρ < 1`, and let `L ≥ 0`. The floors of constant work `W` stay within `L` over every horizon exactly when
`W ≤ L(1 − ρ)/φ₀`. -/
theorem floor_total_le_iff (φ₀ ρ L W : ℝ) (hφ₀ : 0 < φ₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hL : 0 ≤ L) :
    (∀ T : ℕ, ∑ t ∈ Finset.range T, φ₀ * ρ ^ t * W ≤ L) ↔ W ≤ L * (1 - ρ) / φ₀ := by
  sorry

/-- **Proposition 8.1(c) with (a): no policy sustains more.** If every round's certified hazard is at least the floor
`φ₀·ρ^t` times its work, the certified hazards stay within `L` over every horizon, and every round's work is at least
`W`, then `W ≤ L(1 − ρ)/φ₀`. -/
theorem geometric_work_cap (φ₀ ρ L W : ℝ) (w h : ℕ → ℝ) (hφ₀ : 0 < φ₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hh : ∀ t, φ₀ * ρ ^ t * w t ≤ h t) (hL : ∀ T : ℕ, ∑ t ∈ Finset.range T, h t ≤ L)
    (hW : ∀ t, W ≤ w t) :
    W ≤ L * (1 - ρ) / φ₀ := by
  sorry

/-- **Negative control: a floor under the charge does not certify the work.** With `L = 1/10`, `φ₀ = 1/20` and
`ρ = 1/2`, the work `L(1 − ρ)/φ₀` is `1`. The charges `h t = 2·φ t·1` meet the premise `h t ≥ φ t·W`, the floors of that
work stay within `L` over every horizon, and the charges of the first two rounds already exceed `L`. -/
theorem floor_not_sufficient :
    (1 / 10 : ℝ) * (1 - 1 / 2) / (1 / 20) = 1 ∧
      (∀ t : ℕ, (1 / 20 : ℝ) * (1 / 2) ^ t * 1 ≤ 2 * (1 / 20 * (1 / 2) ^ t * 1)) ∧
      (∀ T : ℕ, ∑ t ∈ Finset.range T, (1 / 20 : ℝ) * (1 / 2) ^ t * 1 ≤ 1 / 10) ∧
      (1 / 10 : ℝ) < ∑ t ∈ Finset.range 2, 2 * (1 / 20 * (1 / 2) ^ t * 1) := by
  sorry

/-! ## What an upper bound on the charge allows -/

/-- **Proposition 8.1(c), repaired: sufficiency.** Let the charge `h t` that the ledger debits for a round's work be at
most `κ₀·ρ^t·W`, with `κ₀ > 0` and `0 ≤ ρ < 1`: an upper bound on the certified hazard per unit of work that falls
geometrically. Let the other charges `c t` to the same allowance have partial sums at most `C ≤ L`. If
`W ≤ (L − C)(1 − ρ)/κ₀`, the charges stay within `L` over every horizon. -/
theorem upper_charge_sustained (κ₀ ρ L C W : ℝ) (h c : ℕ → ℝ) (hκ₀ : 0 < κ₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : C ≤ L) (hW : W ≤ (L - C) * (1 - ρ) / κ₀) (hh : ∀ t, h t ≤ κ₀ * ρ ^ t * W)
    (hc : ∀ T : ℕ, ∑ t ∈ Finset.range T, c t ≤ C) (T : ℕ) :
    ∑ t ∈ Finset.range T, (h t + c t) ≤ L := by
  sorry

/-- **The charge of the common cap (Section 8; Section 10's round).** With `m ≤ n` parties counted and every one of the
`n` parties served `θ`, the certified hazard `γ·ῑ·Top_m(e) + Σ_p u_p·e_p` is the rate `κ = γ·ῑ·m/n + (Σ_p u_p)/n` times
the round's work `W = Σ_p e_p = n·θ`. -/
theorem common_cap_charge {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : m ≤ Fintype.card ι)
    (γ iota θ : ℝ) (u : ι → ℝ) :
    γ * iota * topSum m (fun _ : ι => θ) + ∑ p, u p * θ =
      (γ * iota * ((m : ℝ) / Fintype.card ι) + (∑ p, u p) / Fintype.card ι) * ∑ _p : ι, θ := by
  sorry

/-- **When the charge is the floor.** With potency `γ > 0`, the adversary's share `r = m/n > 0`, a certified escape
chance `ῑ ≥ s` and a mean own hazard `ū ≥ 0`, the rate `κ = γ·ῑ·r + ū` is at least the floor `φ = γ·s·r`, and equals it
exactly when `ῑ = s` and `ū = 0`. -/
theorem charge_ge_floor (γ s iota ubar r : ℝ) (hγ : 0 < γ) (hr : 0 < r) (hs : s ≤ iota) (hu : 0 ≤ ubar) :
    γ * s * r ≤ γ * iota * r + ubar ∧ (γ * iota * r + ubar = γ * s * r ↔ iota = s ∧ ubar = 0) := by
  sorry

/-- **No finite number of authorizers reaches the floor (Proposition 7.1's form of `ῑ`).** For `s < 1` and
`ρ_A > 0`, the escape chance `s + (1 − s)·ρ_A^k` of `k` authorizers is above `s` for every `k`. -/
theorem finite_checks_above_floor (s ρA : ℝ) (k : ℕ) (hs : s < 1) (hρ : 0 < ρA) :
    s < s + (1 - s) * ρA ^ k := by
  sorry

/-! ## The worked example -/

/-- The charge per unit of work of the common cap in the round of Section 10 at two authorizers:
`κ = γ·ῑ·m/n + U/n` with `γ = 1/1000`, `ῑ = 1/100 + (99/100)·(77/500)²`, `m/n = 6/100` and
`U/n = (90·10⁻⁷ + 10·10⁻⁵)/100`. -/
noncomputable def kappa2 : ℝ :=
  1 / 1000 * (1 / 100 + 99 / 100 * (77 / 500) ^ 2) * (6 / 100) + (90 * (1 / 10 ^ 7) + 10 * (1 / 10 ^ 5)) / 100

/-- **The worked example of Section 8, with the charge beside the floor.** With the floor `φ = 3/5000000` and the
allowance `9/1000`: the floor allows at most `150` a round forever when it falls by the factor `0.99` a round, and `15`
at `0.999`. The charge of the common cap at two authorizers is `κ = 3873413/1250000000000`, `5.16` times the floor; full
service of `100` a round at that charge lasts `29.04` rounds; a charge falling from `κ` by the factor `0.99` a round
sustains `29.04` a round forever, and by `0.999`, `2.904`. The work `150` a round, charged at `κ·0.99^t`, is within the
allowance after `21` rounds and has overspent it after `22`. -/
theorem worked_charge :
    (9 / 1000 : ℝ) * (1 - 99 / 100) / (3 / 5000000) = 150 ∧
      (9 / 1000 : ℝ) * (1 - 999 / 1000) / (3 / 5000000) = 15 ∧
      kappa2 = 3873413 / 1250000000000 ∧
      |kappa2 / (3 / 5000000) - 516 / 100| ≤ 1 / 200 ∧
      |(9 / 1000 : ℝ) / (100 * kappa2) - 2904 / 100| ≤ 1 / 200 ∧
      |(9 / 1000 : ℝ) * (1 - 99 / 100) / kappa2 - 2904 / 100| ≤ 1 / 200 ∧
      |(9 / 1000 : ℝ) * (1 - 999 / 1000) / kappa2 - 2904 / 1000| ≤ 1 / 2000 ∧
      ∑ t ∈ Finset.range 21, 150 * kappa2 * (99 / 100 : ℝ) ^ t ≤ 9 / 1000 ∧
      (9 / 1000 : ℝ) < ∑ t ∈ Finset.range 22, 150 * kappa2 * (99 / 100 : ℝ) ^ t := by
  sorry

end Veil.Sustain
