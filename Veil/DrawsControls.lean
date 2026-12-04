/-
veil: negative controls for `Veil.Draws`. PROOFS, 4 December 2026.
The statements are those of statements/DrawsControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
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
  intro h
  have h1 := h 2 1 2 0 (by norm_num) le_rfl le_rfl zero_le_one
  norm_num [Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial] at h1

/-- **Control for `draw_example`: drawing distinct units is not drawing seats.** The distinct-unit rule's chance is
not the `0.0037` of uniform draws of seats. -/
theorem draw_units_not_seats :
    ¬ |(∑ j ∈ Finset.Icc 7 13, ((20 : ℕ).choose j : ℝ) * ((16 : ℕ).choose (13 - j) : ℝ) / ((36 : ℕ).choose 13 : ℝ)) -
        37 / 10000| ≤ 1 / 20000 := by
  intro h
  have h1 := draw_example.1
  rw [abs_le] at h h1
  obtain ⟨h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := h1
  linarith

/-- **Control for `lineage_fixed_le`: the form for work that moves freely does not bound fixed routing.** Two parties
with one unit of work each, party `0`'s on lineage `1` and party `1`'s on lineage `0`; the adversary holds party `0`
and lineage `0` (`m = m_L = 1`, `L = 2`, `c = 1`) and controls `2`, above `(1 − 1/2)·Top_1(E) + (1/2)·ΣE = 3/2`. -/
theorem lineage_fixed_not_free_form :
    ¬ ∀ (x : Fin 2 → Fin 2 → ℝ) (A : Finset (Fin 2)) (B : Finset (Fin 2)), (∀ p l, 0 ≤ x p l) → A.card ≤ 1 →
      B.card ≤ 1 →
      ∑ p ∈ A, ∑ l, x p l + ∑ l ∈ B, ∑ p ∈ Finset.univ \ A, x p l ≤
        (1 - 1 / 2) * topSum 1 (fun p => ∑ l, x p l) + 1 / 2 * ∑ p, ∑ l, x p l := by
  intro h
  have hE : (fun p : Fin 2 => ∑ l : Fin 2, if p = l then (0 : ℝ) else 1) = fun _ => 1 := by
    funext p
    fin_cases p <;> simp [Fin.sum_univ_two]
  have hU : (Finset.univ \ {0} : Finset (Fin 2)) = {1} := by decide
  have h1 := h (fun p l => if p = l then 0 else 1) {0} {0} (fun p l => by split_ifs <;> norm_num) (by simp)
    (by simp)
  rw [hE, topSum_const 1 1 (by simp), hU] at h1
  norm_num [Fin.sum_univ_two] at h1

/-- (helper) With one party the sorted values are that party's value. -/
theorem sort_fin1 (e : Fin 1 → ℝ) : (Finset.univ.val.map e).sort (· ≤ ·) = [e 0] := by
  rw [Finset.univ_unique]
  simp

/-- (helper) A strict lexicographic comparison of two one-entry lists is the comparison of the entries. -/
theorem lex_single (a b : ℝ) (h : List.Lex (· < ·) [a] [b]) : a < b := by
  cases h with
  | rel h => exact h
  | cons h => cases h

/-- **Control for `weighted_cap_leximin`: tightness is needed.** One party, `v = 1`, `D = 1`, `a = 1` and the cap
`θ = 0`: the allocation `e = 1` is within the allotment and leximin-better than `min(D, θ) = 0`. -/
theorem weighted_leximin_needs_tight :
    ¬ ∀ (v D e : Fin 1 → ℝ) (a θ : ℝ), (∀ p, 0 < v p) → (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) →
      ∑ p, v p * e p ≤ a → e ≠ (fun p => min (D p) θ) →
      List.Lex (· < ·) ((Finset.univ.val.map e).sort (· ≤ ·))
        ((Finset.univ.val.map fun p => min (D p) θ).sort (· ≤ ·)) := by
  intro h
  have hne : (fun _ : Fin 1 => (1 : ℝ)) ≠ fun p => min ((fun _ : Fin 1 => (1 : ℝ)) p) 0 := by
    intro heq
    have h2 := congrFun heq 0
    norm_num at h2
  have h1 := h (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 0 (fun _ => one_pos) (fun _ => zero_le_one)
    (fun _ => le_rfl) (by simp) hne
  rw [sort_fin1, sort_fin1] at h1
  have h2 := lex_single _ _ h1
  norm_num at h2

/-- **Control for `topSum_eq_lp_at_mth`: the largest exposure is not a minimizer in general.** With exposures `(1, 0)`
and `m = 2`, `Top_2 = 1`, while `2·1 + 0 = 2` at `θ = 1`. -/
theorem lp_not_at_max :
    ¬ ∀ (e : Fin 2 → ℝ), topSum 2 e = 2 * ((Finset.univ.val.map e).sort (· ≤ ·)).getD 1 0 +
      ∑ p, max (e p - ((Finset.univ.val.map e).sort (· ≤ ·)).getD 1 0) 0 := by
  intro h
  have h1 := h ![1, 0]
  have hs : (Finset.univ.val.map (![1, 0] : Fin 2 → ℝ)).sort (· ≤ ·) = [0, 1] := by
    rw [sort_head _ Finset.univ 1 (Finset.mem_univ _) (fun s _ => by fin_cases s <;> simp)]
    have he : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [he]
    simp
  have ht : topSum 2 (![1, 0] : Fin 2 → ℝ) = 1 := by
    obtain ⟨A, hA, hAe⟩ := exists_topSum_eq 2 (![1, 0] : Fin 2 → ℝ) (by simp)
    have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hA)
    rw [← hAe, hAu]
    simp [Fin.sum_univ_two]
  rw [hs, ht] at h1
  norm_num [Fin.sum_univ_two] at h1

end Veil.DrawsControls
