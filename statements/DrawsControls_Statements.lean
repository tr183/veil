/-
veil: negative controls for `Veil.Draws`. STATEMENTS, 4 December 2026.
Every proof here is `sorry`. The proof file `Veil/DrawsControls.lean` repeats every statement word for word.
Each control states, as a negation, that a nearby claim is false: a premise of the matching statement dropped, or its
conclusion changed to a form a reader might expect. Each is a true statement (a counterexample exists, named in its
docstring) and must be provable; the nearby claim itself must not be.
-/
import Veil.Draws

open scoped BigOperators

namespace Veil.DrawsControls

open Veil Veil.Draws

/-- **Control for `draw_without_replacement_le`: the inequality runs one way.** Two seats, one adversarial, both
drawn, honest pass chance `0`: without replacement the panel never passes, while independent draws pass with chance
`1/4`; so independent draws are not bounded by drawing without replacement. -/
theorem draw_one_way :
    ¬ ∀ (N S k : ℕ) (θ : ℝ), S ≤ N → k ≤ N → 0 ≤ θ → θ ≤ 1 →
      ((S : ℝ) / N + (1 - (S : ℝ) / N) * θ) ^ k ≤
        ∑ j ∈ Finset.range (k + 1),
          ((S.choose j : ℝ) * ((N - S).choose (k - j) : ℝ) / (N.choose k : ℝ)) * θ ^ (k - j) := by
  sorry

/-- **Control for `draw_example`: drawing distinct units is not drawing seats.** The distinct-unit rule's chance is
not the `0.0037` of uniform draws of seats. -/
theorem draw_units_not_seats :
    ¬ |(∑ j ∈ Finset.Icc 7 13, ((20 : ℕ).choose j : ℝ) * ((16 : ℕ).choose (13 - j) : ℝ) / ((36 : ℕ).choose 13 : ℝ)) -
        37 / 10000| ≤ 1 / 20000 := by
  sorry

/-- **Control for `lineage_fixed_le`: the form for work that moves freely does not bound fixed routing.** Two parties
with one unit of work each, party `0`'s on lineage `1` and party `1`'s on lineage `0`; the adversary holds party `0`
and lineage `0` (`m = m_L = 1`, `L = 2`, `c = 1`) and controls `2`, above `(1 − 1/2)·Top_1(E) + (1/2)·ΣE = 3/2`. -/
theorem lineage_fixed_not_free_form :
    ¬ ∀ (x : Fin 2 → Fin 2 → ℝ) (A : Finset (Fin 2)) (B : Finset (Fin 2)), (∀ p l, 0 ≤ x p l) → A.card ≤ 1 →
      B.card ≤ 1 →
      ∑ p ∈ A, ∑ l, x p l + ∑ l ∈ B, ∑ p ∈ Finset.univ \ A, x p l ≤
        (1 - 1 / 2) * topSum 1 (fun p => ∑ l, x p l) + 1 / 2 * ∑ p, ∑ l, x p l := by
  sorry

/-- **Control for `weighted_cap_leximin`: tightness is needed.** One party, `v = 1`, `D = 1`, `a = 1` and the cap
`θ = 0`: the allocation `e = 1` is within the allotment and leximin-better than `min(D, θ) = 0`. -/
theorem weighted_leximin_needs_tight :
    ¬ ∀ (v D e : Fin 1 → ℝ) (a θ : ℝ), (∀ p, 0 < v p) → (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) →
      ∑ p, v p * e p ≤ a → e ≠ (fun p => min (D p) θ) →
      List.Lex (· < ·) ((Finset.univ.val.map e).sort (· ≤ ·))
        ((Finset.univ.val.map fun p => min (D p) θ).sort (· ≤ ·)) := by
  sorry

/-- **Control for `topSum_eq_lp_at_mth`: the largest exposure is not a minimizer in general.** With exposures `(1, 0)`
and `m = 2`, `Top_2 = 1`, while `2·1 + 0 = 2` at `θ = 1`. -/
theorem lp_not_at_max :
    ¬ ∀ (e : Fin 2 → ℝ), topSum 2 e = 2 * ((Finset.univ.val.map e).sort (· ≤ ·)).getD 1 0 +
      ∑ p, max (e p - ((Finset.univ.val.map e).sort (· ≤ ·)).getD 1 0) 0 := by
  sorry

end Veil.DrawsControls
