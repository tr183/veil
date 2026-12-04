/-
veil: wrongful findings over an honest party's life (Proposition 7.15(b), Section 7; branches, Section 15.4). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Lifetime.lean` repeats every definition and statement word for word.
The model is `Veil.Removal`'s tree: at each history (newest outcome first) a nonnegative `law` on the next round's
outcome, which may depend on everything seen. An outcome records the trials the honest party faces in that round (`nt`,
over whichever identity it holds then) and whether a wrongful finding is made against it (`found`). The cap, exit at the
cap and return as a newcomer are part of the law, so a statement that holds for every law holds whatever the cap.
Proposition 7.15(a) and (c) are in the package (`Veil.tail_antitone`, `expected_charge_le`,
`Veil.binomial_lower_tail_tendsto_zero`).
-/
import Veil.Removal

open scoped BigOperators

namespace Veil.Lifetime

open Veil

variable {α : Type} [Fintype α]

/-- **Proposition 7.15(b).** If in every reachable round the chance of a wrongful finding is at most `w` times the
expected number of trials in that round, given the past (each trial finds against the party wrongly with chance at most
`w` given the past, summed over the round's trials), then over the party's first `t` rounds the chance of a wrongful
finding is at most `w·E[N_t]`, with `N_t` the trials in those rounds over all the identities it holds in turn, whatever
the cap. -/
theorem lifetime_wrongful (law : List α → α → ℝ) (found : List α → α → Bool) (nt : List α → α → ℝ) (w : ℝ)
    (hlaw0 : ∀ h x, 0 ≤ law h x)
    (hround : ∀ h, raceReach law h →
      ∑ x, law h x * (if found h x then 1 else 0) ≤ w * ∑ x, law h x * nt h x) (t : ℕ) :
    firstHarm law found t [] ≤ w * expTotal law nt t [] := by
  sorry

/-- **The protection is a rate.** Under the premises of `lifetime_wrongful`, with the law summing to one, `w ≥ 0`,
`nt ≥ 0`, and the expected trials of the round after every reachable history with `i` rounds behind it at most `r_i`
(the rate of referral), the chance of a wrongful finding within `t` rounds is at most `w·(r_0 + … + r_{t−1})`; at a
constant rate `r_H` it is at most `w·r_H·t`. A promise over the whole life is kept when `Σ_t w·r_{H,t}` converges. -/
theorem lifetime_rate (law : List α → α → ℝ) (found : List α → α → Bool) (nt : List α → α → ℝ) (w : ℝ)
    (r : ℕ → ℝ) (hlaw0 : ∀ h x, 0 ≤ law h x) (hlaw1 : ∀ h, ∑ x, law h x = 1) (hw : 0 ≤ w)
    (hnt : ∀ h x, 0 ≤ nt h x)
    (hround : ∀ h, raceReach law h →
      ∑ x, law h x * (if found h x then 1 else 0) ≤ w * ∑ x, law h x * nt h x)
    (hrate : ∀ h, raceReach law h → ∑ x, law h x * nt h x ≤ r h.length) (t : ℕ) :
    firstHarm law found t [] ≤ w * ∑ i ∈ Finset.range t, r i := by
  sorry

/-- **Branches, worked (Section 15.4).** A charge to a branch is a charge to each member. At a trial's wrongful chance
`w = 1.376 × 10⁻⁴`, a branch of ten is charged wrongly with chance at most `10·w`, which is `1.4 × 10⁻³` (as is the
chance `1 − (1 − w)^10` with independent members), and a branch of fifty with `50·w`, which is `6.9 × 10⁻³` (as is
`1 − (1 − w)^50`); so `ε_W = 1/100` allows the first seven such trials (`7·10·w ≤ ε_W < 8·10·w`) and the second one
(`50·w ≤ ε_W < 2·50·w`). -/
theorem worked_branch_trials (w : ℝ) (hw : w = 1376 / 10 ^ 7) :
    |10 * w - 14 / 10000| ≤ 1 / 20000 ∧ |1 - (1 - w) ^ 10 - 14 / 10000| ≤ 1 / 20000 ∧
      |50 * w - 69 / 10000| ≤ 1 / 20000 ∧ |1 - (1 - w) ^ 50 - 69 / 10000| ≤ 1 / 20000 ∧
      7 * (10 * w) ≤ 1 / 100 ∧ (1 / 100 : ℝ) < 8 * (10 * w) ∧
      50 * w ≤ 1 / 100 ∧ (1 / 100 : ℝ) < 2 * (50 * w) := by
  sorry

end Veil.Lifetime
