/-
veil: what a record of no harm certifies (Proposition 8.3). STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/Evidence.lean` repeats every definition and statement word for word.
Proposition 8.3: what a record of no harm certifies; evidence that grows only linearly; what a finite sum needs. Version
1 was written from a draft module that had proofs, not read blind; the proofs were removed mechanically, the namespace
renamed, nothing else changed. The blind read then gave the docstrings the paper's proposition number (8.3) and added
two statements, `zero_record_bound_records` (8.3(a) over records, with the estimator and the law in the statement) and
`evidence_floors_not_summable` (8.3(b)'s "the floors have no finite sum"). `Veil.Generations` supplies the floors of
Proposition 8.1.
-/
import Mathlib
import Veil.Generations

open scoped BigOperators

namespace Veil.Evidence

/-- (arithmetic) For `y ≥ 0`, `y / (1 + y) ≤ 1 - exp (-y)`. -/
theorem div_one_add_le_one_sub_exp (y : ℝ) (hy : 0 ≤ y) : y / (1 + y) ≤ 1 - Real.exp (-y) := by
  sorry

/-- **Proposition 8.3(a), the zero record.** Let `0 < δ < 1` and `N > 0`. Suppose a rule's value `b` on the record with
no blind draw is such that, at every blind chance `x ∈ (0, 1)` with `b < x`, the rule fails (bounds below the truth)
with chance at least `(1 - x)^N`, the chance of that record; and suppose the rule is valid: at every such `x` it fails
with chance at most `δ`. Then `b ≥ 1 - δ^(1/N)`, written `1 - exp (log δ / N)`. -/
theorem zero_record_bound (δ b : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) (fail : ℝ → ℝ)
    (hfail : ∀ x, 0 < x → x < 1 → b < x → (1 - x) ^ N ≤ fail x)
    (hvalid : ∀ x, 0 < x → x < 1 → fail x ≤ δ) :
    1 - Real.exp (Real.log δ / N) ≤ b := by
  sorry

/-- **Proposition 8.3(a), over records.** Let `0 < δ < 1` and `N > 0`. A record of `N` draws says which draws were
blind (`r : Fin N → Bool`). Under the blind chance `x`, the draws are independent, and the record `r` has chance
`∏ i, (x if r i, else 1 - x)`. A rule `U` gives a bound for each record. If the rule is valid at level `δ` under every
such law, that is, at every `x ∈ (0, 1)` the records on which `U r < x` have total chance at most `δ`, then its value
on the record with no blind draw is at least `1 - δ^(1/N)`, written `1 - exp (log δ / N)`. -/
theorem zero_record_bound_records (δ : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (U : (Fin N → Bool) → ℝ)
    (hvalid : ∀ x : ℝ, 0 < x → x < 1 →
      ∑ r : Fin N → Bool, (if U r < x then ∏ i, (if r i then x else 1 - x) else 0) ≤ δ) :
    1 - Real.exp (Real.log δ / N) ≤ U (fun _ => false) := by
  sorry

/-- **Proposition 8.3(a), in closed form.** With `a = log (1/δ)`, the bound of `zero_record_bound` is at least
`a / (N + a)`. -/
theorem zero_record_bound_ge (δ : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (1 / δ) / (N + Real.log (1 / δ)) ≤ 1 - Real.exp (Real.log δ / N) := by
  sorry

/-- **Proposition 8.3(b), evidence that grows linearly.** For `a, B > 0` and `N₀ ≥ 0`, the zero-record bounds
`a / (N₀ + B t + a)` after `N₀ + B t` draws have no finite sum. -/
theorem evidence_floor_not_summable (a B N₀ : ℝ) (ha : 0 < a) (hB : 0 < B) (hN₀ : 0 ≤ N₀) :
    ¬ Summable (fun t : ℕ => a / (N₀ + B * t + a)) := by
  sorry

/-- **Proposition 8.3(b), the floors.** If each round's floor `φ t` is at least `g > 0` times the zero-record bound
after `N₀ + B t` draws, with `a, B > 0` and `N₀ ≥ 0`, the floors have no finite sum. -/
theorem evidence_floors_not_summable (φ : ℕ → ℝ) (g a B N₀ : ℝ) (hg : 0 < g) (ha : 0 < a) (hB : 0 < B)
    (hN₀ : 0 ≤ N₀) (hφ : ∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) :
    ¬ Summable φ := by
  sorry

/-- **Proposition 8.3(b) with Proposition 8.1(b).** If each round's floor per unit of work is at least `g > 0` times
the zero-record bound after `N₀ + B t` draws, no policy keeps every round's certified work at a level `W > 0`
forever: the certified hazards eventually exceed any allowance `L`. -/
theorem no_work_on_linear_evidence (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ) (hg : 0 < g) (ha : 0 < a) (hB : 0 < B)
    (hN₀ : 0 ≤ N₀) (hφ : ∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) (hW0 : 0 < W) (hh : ∀ t, φ t * w t ≤ h t)
    (hW : ∀ t, W ≤ w t) :
    ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  sorry

/-- **Proposition 8.3(c), what a finite sum needs.** If every round's floor is at least `g > 0` times the zero-record
bound after `N t ≥ 1` draws and the floors have a finite sum, then so does `1 / N t`: the draws must grow faster than
linearly. -/
theorem summable_needs_draws (φ N : ℕ → ℝ) (g a : ℝ) (hg : 0 < g) (ha : 0 < a) (hN : ∀ t, 1 ≤ N t)
    (hφ : ∀ t, g * (a / (N t + a)) ≤ φ t) (hs : Summable φ) :
    Summable (fun t => 1 / N t) := by
  sorry

end Veil.Evidence
