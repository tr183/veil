/-
veil: negative controls for `Veil.Ancestry`. PROOFS, 4 December 2026.
The statements are those of statements/AncestryControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Ancestry

open scoped BigOperators

namespace Veil.AncestryControls

open Veil Veil.Ancestry

/-- **Control for `least_potent_deliberate`: the caps must be nonnegative.** One party, `m = 1`, `c = 1`, `c_F = 0`,
`θ = −1`, `θ_F = 0`, `e = −1` and the empty coalition: it controls `0`, above `m·(c·θ + c_F·θ_F) = −1`. -/
theorem deliberate_needs_nonneg_cap :
    ¬ ∀ (m : ℕ) (c cF θ θF : ℝ) (e eF : Fin 1 → ℝ) (A : Finset (Fin 1)), 0 ≤ c → 0 ≤ cF → 0 ≤ θF →
      (∀ p, e p ≤ θ) → (∀ p, eF p ≤ θF) → A.card ≤ m →
      ∑ p ∈ A, (c * e p + cF * eF p) ≤ m * (c * θ + cF * θF) := by
  intro H
  have := H 1 1 0 (-1) 0 (fun _ => -1) (fun _ => 0) ∅ (by norm_num) le_rfl le_rfl (fun _ => le_rfl)
    (fun _ => le_rfl) (by simp)
  norm_num at this

/-- **Control for `least_potent_unit_cost`: demand must not bind.** One party, `m = 0`, `c = c_F = 0`, `θ = 1`,
`θ_F = 0`, `u = 1`, `u_F = 0` and demands `0`: the left side is `0`, while `θ·(c·m + U) = 1`. -/
theorem unit_cost_needs_demand :
    ¬ ∀ (m : ℕ) (c cF θ θF : ℝ) (u uF D DF : Fin 1 → ℝ),
      m * (c * θ + cF * θF) + ∑ p, (u p * min (D p) θ + uF p * min (DF p) θF) =
        θ * (c * m + ∑ p, u p) + θF * (cF * m + ∑ p, uF p) := by
  intro H
  have := H 0 0 0 1 0 (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
  norm_num [min_def] at this

/-- **Control for `ancestry_even`: `r ≤ n_L` is needed.** With one lineage, `r = 2`, `m_L = 0`, `W = 1` and `M = ∅`
there is no set of two lineages, so the routed work controlled is `0`, while `σ_2·W = 1` (`C(1, 2) = 0`). -/
theorem ancestry_even_needs_r_le :
    ∑ S ∈ (Finset.univ : Finset (Fin 1)).powersetCard 2,
        (if (S ∩ (∅ : Finset (Fin 1))).Nonempty then (1 : ℝ) / ((1 : ℕ).choose 2 : ℝ) else 0) ≠
      sigmaShare 1 0 2 * 1 := by
  have h : (Finset.univ : Finset (Fin 1)).powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
  have h2 : Nat.choose 1 2 = 0 := by decide
  rw [h, Finset.sum_empty]
  norm_num [sigmaShare, h2]

/-- **Control for `sigma_bounds`: `m_L ≤ n_L` is needed.** With `n_L = 1`, `m_L = 3` and `r = 1`, `σ_1 = 1` while
`1 − (1 − 3/1)^1 = 3`. -/
theorem sigma_bounds_needs_mL_le : ¬ (1 - (1 - (3 : ℝ) / 1) ^ 1 ≤ sigmaShare 1 3 1) := by
  have h1 : Nat.choose 0 1 = 0 := by decide
  norm_num [sigmaShare, h1]

/-- **Control for `sigma_bounds`: the lower bound is not the value.** Among five lineages with one adversarial and two
sources, `σ_2 = 2/5`, not `1 − (4/5)² = 9/25`: the sources of one configuration are distinct lineages, not
independent draws. -/
theorem sigma_not_independent_form : sigmaShare 5 1 2 ≠ 1 - (1 - (1 : ℝ) / 5) ^ 2 := by
  have h1 : Nat.choose 4 2 = 6 := by decide
  have h2 : Nat.choose 5 2 = 10 := by decide
  norm_num [sigmaShare, h1, h2]

/-- **Control for `sigma_bounds`: the union bound is not attained in general.** Among five lineages with two
adversarial and two sources, `σ_2 = 7/10 < 2·2/5`. -/
theorem sigma_below_union : sigmaShare 5 2 2 < 2 * (2 : ℝ) / 5 := by
  have h1 : Nat.choose 3 2 = 3 := by decide
  have h2 : Nat.choose 5 2 = 10 := by decide
  norm_num [sigmaShare, h1, h2]

/-- **Control for `ancestry_parties_even`: `m ≤ n` is needed.** With one party of work `1` held by the adversary,
`m = 2` (so `Top_2` of one party is `0` by convention), one lineage, `r = 1`, `m_L = 0` and `M = ∅`, the controlled
work is `1`, above `(1 − σ_1)·Top_2(E) + σ_1·ΣE = 0`. -/
theorem parties_even_needs_m_le :
    ¬ (∑ p : Fin 1, ∑ S ∈ (Finset.univ : Finset (Fin 1)).powersetCard 1,
          (if p ∈ (Finset.univ : Finset (Fin 1)) ∨ (S ∩ (∅ : Finset (Fin 1))).Nonempty then
            (1 : ℝ) / ((1 : ℕ).choose 1 : ℝ) else 0) ≤
        (1 - sigmaShare 1 0 1) * topSum 2 (fun _ : Fin 1 => (1 : ℝ)) + sigmaShare 1 0 1 * ∑ _p : Fin 1, (1 : ℝ)) := by
  rw [topSum_of_lt (fun _ : Fin 1 => (1 : ℝ)) (by simp : Fintype.card (Fin 1) < 2)]
  have hσ : sigmaShare 1 0 1 = 0 := by simp [sigmaShare]
  rw [hσ]
  norm_num

/-- **Control for `ancestry_parties_lower`: a second source counts.** One party with work `1` on one configuration
derived from both of two lineages; the adversary holds no party (`m = 0`) and lineage `0` (`m_L = 1`). It controls `1`,
above the one-source form of Proposition 6.3, `(1 − 1/2)·Top_0(E) + (1/2)·ΣE = 1/2`. -/
theorem two_sources_exceed_one_source_form :
    (1 - (1 : ℝ) / 2) * topSum 0 (fun _ : Fin 1 => (1 : ℝ)) + 1 / 2 * ∑ _p : Fin 1, (1 : ℝ) <
      ∑ p : Fin 1, ∑ _κ : Unit,
        (if p ∈ (∅ : Finset (Fin 1)) ∨ ((Finset.univ : Finset (Fin 2)) ∩ {0}).Nonempty then (1 : ℝ) else 0) := by
  rw [topSum_const (ι := Fin 1) 0 1 (Nat.zero_le _)]
  have h : ((Finset.univ : Finset (Fin 2)) ∩ {0}).Nonempty := ⟨0, by simp⟩
  norm_num [h]

/-- (helper) `Top_0` of anything is `0`. -/
theorem blind_topSum_zero {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ℝ) : topSum 0 f = 0 := by
  apply le_antisymm
  · rw [topSum_le_iff 0 f 0 (Nat.zero_le _)]
    intro A hA
    simp [Finset.card_eq_zero.mp hA]
  · have := le_topSum 0 f ∅ rfl
    rwa [Finset.sum_empty] at this

/-- (helper) With one party the sorted exposures are that party's exposure. (Copied from release 9's
`Veil.DrawsControls.sort_fin1`.) -/
theorem blind_sort_fin1 (e : Fin 1 → ℝ) : (Finset.univ.val.map e).sort (· ≤ ·) = [e 0] := by
  rw [Finset.univ_unique]
  simp

/-- (helper) Lexicographic order on one-element lists is the order of the elements. (Copied from release 9's
`Veil.DrawsControls.lex_single`.) -/
theorem blind_lex_single (a b : ℝ) (h : List.Lex (· < ·) [a] [b]) : a < b := by
  cases h with
  | rel h => exact h
  | cons h => cases h

/-- **Control for `jurisdiction_cap_leximin`: `m > 0` is needed.** With `m = m_J = 0`, `u = 0` and `c = 1` the hazard
is `0` for every allocation; one party with demand `1`, the cap `θ = 0` (tight at `a = 0`), and `e = 1` is within the
allotment and leximin-better than `min(D, θ) = 0`. -/
theorem jurisdiction_leximin_needs_m_pos :
    ¬ ∀ (host : Fin 1 → Fin 1) (mJ : ℕ) (c a θ : ℝ) (u D e : Fin 1 → ℝ), 0 < c → (∀ p, 0 ≤ u p) →
      ((∀ q, D q ≤ θ) ∨ hazardJ host 0 mJ c u (fun p => min (D p) θ) = a) →
      (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) → hazardJ host 0 mJ c u e ≤ a → (e ≠ fun p => min (D p) θ) →
      List.Lex (· < ·) ((Finset.univ.val.map e).sort (· ≤ ·))
        ((Finset.univ.val.map fun p => min (D p) θ).sort (· ≤ ·)) := by
  intro H
  have h := H id 0 1 0 0 (fun _ => 0) (fun _ => 1) (fun _ => 1) one_pos (fun _ => le_rfl)
    (Or.inr (by simp [hazardJ, blind_topSum_zero])) (fun _ => zero_le_one) (fun _ => le_rfl)
    (by simp [hazardJ, blind_topSum_zero])
    (by
      intro he
      have := congrFun he 0
      norm_num [min_def] at this)
  rw [blind_sort_fin1, blind_sort_fin1] at h
  have := blind_lex_single _ _ h
  norm_num [min_def] at this

/-- **Control for `shared_kinds_le`: the work must be nonnegative.** One party, no kinds of shared component, one item
of work `−1`, `m = 1` and the empty coalition: it controls `0`, above `Top_1(E) = −1`. -/
theorem kinds_needs_nonneg_work :
    ¬ (∑ w ∈ (Finset.univ : Finset Unit).filter (fun w => w ∈ (∅ : Finset Unit)), (-1 : ℝ) ≤
        topSum 1 (fun p : Unit => ∑ w ∈ (Finset.univ : Finset Unit).filter (fun w => w = p), (-1 : ℝ))) := by
  have hf : (fun p : Unit => ∑ w ∈ (Finset.univ : Finset Unit).filter (fun w => w = p), (-1 : ℝ)) =
      fun _ => -1 := by
    funext p
    simp
  rw [hf, topSum_const (ι := Unit) 1 (-1) (by simp)]
  norm_num

/-- **Control for `class_term_ge_lineage`: the exposures must be nonnegative.** Exposures `(1, −1)`, `m = 1`,
`m_L = 0` of `n_L = 2`, `c = 1`: the term of Proposition 6.3 is `Top_1 = 1`, above `c·Σe = 0`. -/
theorem class_term_needs_nonneg :
    ¬ (1 * (1 - ((0 : ℕ) : ℝ) / (2 : ℕ)) * topSum 1 (![1, -1] : Fin 2 → ℝ) +
          1 * (((0 : ℕ) : ℝ) / (2 : ℕ)) * ∑ p, (![1, -1] : Fin 2 → ℝ) p ≤
        1 * ∑ p, (![1, -1] : Fin 2 → ℝ) p) := by
  have h1 := le_topSum 1 (![1, -1] : Fin 2 → ℝ) {0} (Finset.card_singleton 0)
  rw [Finset.sum_singleton] at h1
  norm_num [Fin.sum_univ_two] at h1 ⊢
  linarith

/-- **Control for `class_cap`: `c·n + U > 0` is needed.** With `c = 0`, `u = 0`, `a = 0` and `θ = 1` the hazard `0`
is within `a`, while `a/(c·n + U) = 0/0 = 0 < θ`. -/
theorem class_cap_needs_pos :
    ¬ ((0 : ℝ) * topSum (Fintype.card (Fin 1)) (fun _ : Fin 1 => (1 : ℝ)) + ∑ _p : Fin 1, (0 : ℝ) * 1 ≤ 0 ↔
        (1 : ℝ) ≤ 0 / (0 * Fintype.card (Fin 1) + ∑ _p : Fin 1, (0 : ℝ))) := by
  norm_num

end Veil.AncestryControls
