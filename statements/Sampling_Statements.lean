/-
veil: release 46, drawing without replacement with chances that differ (Section S5, "The simulations as checks", "Authorizers"). STATEMENTS, 9 December 2026.
Every proof here is `sorry`. The proof file `Veil/Sampling.lean` repeats every statement word for word. This file was
made from the proof file by replacing each proof with `sorry`.
A panel drawn uniformly without replacement from a pool, its seats passing an attempt independently with chances that
may differ from seat to seat, passes in full no more often than a panel of independent draws: at most the `k`-th power
of the seats' mean chance (Hoeffding 1963, Theorem 4, for the product), proved through Chebyshev's sum inequality on
the elementary symmetric sums (`draw_mixed_chances_le`); so the escape chance of such a panel is within the formula of
Proposition 7.1 (`drawn_mixed_escape_le`). `Veil.Draws.draw_without_replacement_le` (release 9) is the case of one
common chance for the honest seats. Section S5 of the supplement, "The simulations as checks", "Authorizers".
-/
import Mathlib

open scoped BigOperators
open Finset

namespace Veil.Sampling

variable {ι : Type*} [DecidableEq ι]

/-- The `k`-th elementary symmetric sum of `z` over `s`: the sum, over the `k`-element subsets of `s`, of the products
of `z` over them. Divided by `C(|s|, k)` it is the chance that `k` seats drawn uniformly without replacement from `s`
all pass, seat `i` passing with chance `z i` independently of the others. -/
noncomputable def esymm (z : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ := ∑ T ∈ s.powersetCard k, ∏ i ∈ T, z i

omit [DecidableEq ι] in
/-- (helper) `e_0 = 1`. -/
theorem esymm_zero (z : ι → ℝ) (s : Finset ι) : esymm z s 0 = 1 := by
  sorry

omit [DecidableEq ι] in
/-- (helper) Sums of products of nonnegative numbers are nonnegative. -/
theorem esymm_nonneg (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (s : Finset ι) (k : ℕ) : 0 ≤ esymm z s k := by
  sorry

omit [DecidableEq ι] in
/-- (helper) The empty set has no subset of `k + 1` elements. -/
theorem esymm_empty_succ (z : ι → ℝ) (k : ℕ) : esymm z ∅ (k + 1) = 0 := by
  sorry

/-- (helper) Splitting the subsets by whether they hold `i`: for `i ∉ s`,
`e_{k+1}(insert i s) = e_{k+1}(s) + z_i e_k(s)`. -/
theorem esymm_insert (z : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∉ s) (k : ℕ) :
    esymm z (insert i s) (k + 1) = esymm z s (k + 1) + z i * esymm z s k := by
  sorry

/-- (helper) Each `(k + 1)`-subset counted once for each of its members:
`Σ_{i ∈ s} z_i e_k(s ∖ {i}) = (k + 1) e_{k+1}(s)`. -/
theorem sum_mul_esymm_erase (z : ι → ℝ) (s : Finset ι) :
    ∀ k : ℕ, ∑ i ∈ s, z i * esymm z (s.erase i) k = ((k : ℝ) + 1) * esymm z s (k + 1) := by
  sorry

/-- (helper) Each `k`-subset avoided by `|s| − k` members: `Σ_{i ∈ s} e_k(s ∖ {i}) = (|s| − k) e_k(s)`. -/
theorem sum_esymm_erase (z : ι → ℝ) (s : Finset ι) :
    ∀ k : ℕ, ∑ i ∈ s, esymm z (s.erase i) k = ((s.card : ℝ) - k) * esymm z s k := by
  sorry

/-- (helper) For `i ≠ j` in `s`: `e_{k+1}(s ∖ {i}) − e_{k+1}(s ∖ {j}) = (z_j − z_i) e_k(s ∖ {i, j})`. -/
theorem esymm_erase_sub (z : ι → ℝ) {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (k : ℕ) :
    esymm z (s.erase i) (k + 1) - esymm z (s.erase j) (k + 1) =
      (z j - z i) * esymm z ((s.erase i).erase j) k := by
  sorry

/-- (helper) Chebyshev's sum inequality for the deletion sums: for `z ≥ 0`,
`|s| Σ_i e_k(s ∖ {i}) z_i ≤ (Σ_i e_k(s ∖ {i}))(Σ_i z_i)`, since a larger `z_i` leaves a smaller `e_k(s ∖ {i})`. -/
theorem card_mul_sum_le (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (s : Finset ι) (k : ℕ) :
    (s.card : ℝ) * ∑ i ∈ s, esymm z (s.erase i) k * z i ≤
      (∑ i ∈ s, esymm z (s.erase i) k) * ∑ i ∈ s, z i := by
  sorry

/-- (helper) The ratio step: `|s| (k + 1) e_{k+1}(s) ≤ (|s| − k) e_k(s) Σ_{i ∈ s} z_i`. -/
theorem esymm_step (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (s : Finset ι) (k : ℕ) :
    (s.card : ℝ) * (((k : ℝ) + 1) * esymm z s (k + 1)) ≤ ((s.card : ℝ) - k) * esymm z s k * ∑ i ∈ s, z i := by
  sorry

/-- (helper) `e_k(s) ≤ C(|s|, k) m^k` for `k ≤ |s|`, `m` the mean of `z` over a nonempty `s`. -/
theorem esymm_le_choose_mul_pow (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) (s : Finset ι) (hs : 0 < s.card) :
    ∀ k, k ≤ s.card → esymm z s k ≤ (s.card.choose k : ℝ) * ((∑ i ∈ s, z i) / s.card) ^ k := by
  sorry

/-- **Drawing without replacement passes no more often than drawing independently, whatever each seat's chance (Section S5, "The simulations as checks", "Authorizers").**
Let the seats of a pool be the finite type `ι`, seat `i` passing an attempt with chance `z i ≥ 0`, independently of
the others (an adversarial seat with chance `1`, an honest one with the chance that it misses). A panel of `k` seats
drawn uniformly without replacement passes the attempt in full with chance equal to the mean, over the `k`-element
sets of seats, of the products of their pass chances. That mean is at most `ρ^k`, `ρ` the mean pass chance of a seat,
which is the chance that `k` seats drawn independently all pass (Hoeffding 1963, Theorem 4, for this function). -/
theorem draw_mixed_chances_le {κ : Type*} [Fintype κ] [DecidableEq κ] (z : κ → ℝ) (hz : ∀ i, 0 ≤ z i)
    (k : ℕ) (hk : k ≤ Fintype.card κ) :
    (∑ T ∈ (univ : Finset κ).powersetCard k, ∏ i ∈ T, z i) / ((Fintype.card κ).choose k : ℝ) ≤
      ((∑ i, z i) / Fintype.card κ) ^ k := by
  sorry

/-- **The escape chance of a panel drawn without replacement is within the formula (Section S5, "The simulations as checks", "Authorizers").**
With blind rounds of chance `s ∈ [0, 1]`, the escape chance `s + (1 − s)·P` of a panel of `k` seats drawn uniformly
without replacement, `P` the chance that all `k` pass, is at most `s + (1 − s)ρ^k` (Proposition 7.1), `ρ` the mean
pass chance of a seat. -/
theorem drawn_mixed_escape_le {κ : Type*} [Fintype κ] [DecidableEq κ] (z : κ → ℝ) (hz : ∀ i, 0 ≤ z i) (s : ℝ)
    (hs1 : s ≤ 1) (k : ℕ) (hk : k ≤ Fintype.card κ) :
    s + (1 - s) * ((∑ T ∈ (univ : Finset κ).powersetCard k, ∏ i ∈ T, z i) / ((Fintype.card κ).choose k : ℝ)) ≤
      s + (1 - s) * ((∑ i, z i) / Fintype.card κ) ^ k := by
  sorry

end Veil.Sampling
