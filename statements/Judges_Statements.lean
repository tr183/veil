/-
veil: the common-cause floor for findings (V4′). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Judges.lean` repeats every statement word for word.
An honest party faces trials `j = 0, 1, …, J − 1`; in trial `j` it is wrongly found against with chance `p j`. If in
every trial all the judges of the panel are wrong at once with chance at least `sJ` (a common cause, as a blind round
is for interception), and the panel finds against the party whenever all its judges are wrong, then `p j ≥ sJ`
however large the panel. The Lean below is algebra on the numbers `p j`; trials, panels and judges are not modeled.
Two readings of the lifetime chance: if the trials are independent it is `1 − ∏_j (1 − p j)` (the first four
theorems); whatever the dependence between trials it is at most `∑_j p j`, the union bound, which is attained when
wrongful findings in different trials exclude one another (the last three).
-/
import Mathlib

open scoped BigOperators

namespace Veil

/-- **V4′, the floor under independent trials.** If every trial's chance of a wrongful finding is between `sJ ≥ 0` and
`1`, the chance of at least one wrongful finding in `J` independent trials is at least `1 − (1 − sJ)^J`. -/
theorem common_failure_floor (sJ : ℝ) (p : ℕ → ℝ) (J : ℕ) (hs : 0 ≤ sJ) (hp0 : ∀ j, sJ ≤ p j)
    (hp1 : ∀ j, p j ≤ 1) :
    1 - (1 - sJ) ^ J ≤ 1 - ∏ j ∈ Finset.range J, (1 - p j) := by
  sorry

/-- **V4′, the floor within the tolerance.** For `sJ ∈ (0, 1)` and `εW ∈ [0, 1)`, the floor `1 − (1 − sJ)^J` stays
within `εW` exactly when `J ≤ log(1 − εW)/log(1 − sJ)`. For independent trials this bound on `J` is necessary for a
lifetime chance within `εW`, not sufficient: the actual chances may exceed `sJ`. -/
theorem trials_cap_iff (sJ εW : ℝ) (hs0 : 0 < sJ) (hs1 : sJ < 1) (hε0 : 0 ≤ εW) (hε1 : εW < 1) (J : ℕ) :
    1 - (1 - sJ) ^ J ≤ εW ↔ (J : ℝ) ≤ Real.log (1 - εW) / Real.log (1 - sJ) := by
  sorry

/-- **V4′, an upper bound on that cap.** For `sJ ∈ (0, 1)` and `εW ∈ [0, 1)`, the cap `log(1 − εW)/log(1 − sJ)` is
at most `−log(1 − εW)/sJ`. -/
theorem trials_cap_le (sJ εW : ℝ) (hs0 : 0 < sJ) (hs1 : sJ < 1) (hε0 : 0 ≤ εW) (hε1 : εW < 1) :
    Real.log (1 - εW) / Real.log (1 - sJ) ≤ -Real.log (1 - εW) / sJ := by
  sorry

/-- **V4′, a lower bound on that cap.** For `sJ ∈ (0, 1)` and `εW ∈ [0, 1)`, the cap `log(1 − εW)/log(1 − sJ)` is at
least `(1 − sJ)·(−log(1 − εW))/sJ`. With `trials_cap_le`, the cap lies in an interval of width `−log(1 − εW)`, less than
one trial when `εW < 1 − 1/e`; relative to `εW/sJ` its ends are `(1 − sJ)·L` and `L`, where
`L = −log(1 − εW)/εW ∈ [1, 1/(1 − εW))` for `εW > 0`. (By `trials_cap_iff` at `J = 1`, the cap is below `1`, so no
trial fits, exactly when `εW < sJ`.) -/
theorem trials_cap_ge (sJ εW : ℝ) (hs0 : 0 < sJ) (hs1 : sJ < 1) (hε0 : 0 ≤ εW) (hε1 : εW < 1) :
    (1 - sJ) * (-Real.log (1 - εW)) / sJ ≤ Real.log (1 - εW) / Real.log (1 - sJ) := by
  sorry

/-- **V4′, the cap under any dependence.** If each of the first `J` trials has `p j` at least `sJ` (`sJ ≤ p j` for
`j < J`), where `p j` is its chance or a charge bounding its chance, and these sum to at most `εW`, then `J·sJ ≤ εW`.
So for `sJ > 0` a lifetime tolerance kept by the union bound, the bound that holds whatever the dependence between
trials, allows at most `εW/sJ` trials. -/
theorem trials_cap_union (sJ εW : ℝ) (p : ℕ → ℝ) (J : ℕ) (hp : ∀ j < J, sJ ≤ p j)
    (hsum : ∑ j ∈ Finset.range J, p j ≤ εW) :
    (J : ℝ) * sJ ≤ εW := by
  sorry

/-- **V4′, decaying charges stop early.** V4 charges its `n`-th trial `εW/(n(n + 1))`, so trial `j` (the `(j + 1)`-th)
is charged `εW/((j + 1)(j + 2))`. If that charge is still at least the floor `sJ > 0`, then `(j + 1)(j + 2) ≤ εW/sJ`,
so `j + 1 < √(εW/sJ)`. The charges fall, so under V4's sequence fewer than `√(εW/sJ)` trials have charges covering
the floor, against `⌊εW/sJ⌋₊` with even charges, which need the number of trials fixed in advance. -/
theorem decaying_charge_stops (sJ εW : ℝ) (hs : 0 < sJ) (j : ℕ)
    (h : sJ ≤ εW / (((j : ℝ) + 1) * ((j : ℝ) + 2))) :
    ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ εW / sJ := by
  sorry

/-- **V4′, even charges cover the floor up to the cap; they cover the trials only if each also covers the trial's
chance.** Charging each of `J ≥ 1` trials `εW/J` spends exactly `εW`, and each charge is at least the floor `sJ`
exactly when `J·sJ ≤ εW`. -/
theorem even_charges (sJ εW : ℝ) (J : ℕ) (hJ : 0 < J) :
    (∑ _j ∈ Finset.range J, εW / J) = εW ∧ (sJ ≤ εW / J ↔ (J : ℝ) * sJ ≤ εW) := by
  sorry

end Veil
