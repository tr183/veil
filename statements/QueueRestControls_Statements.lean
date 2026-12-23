/-
veil: release 57, controls for Veil.QueueRest. STATEMENTS, 23 December 2026.
Every proof here is `sorry`. The proof file `Veil/QueueRestControls.lean` repeats every statement word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Veil.QueueRest

/-!
# Veil.QueueRestControls: what fails without each premise

* `order_needed`: with the same admitted work and the same completed work, but the latest request first, one request
  waits forever: the discipline "first in, first out" cannot be dropped from Proposition 13.1's bound on a wait.
* `long_review_ends_later`: the paper's case with two seats. Starts in the order of admission do not bound when a review
  ends: a review of four units ends one round after the bound.
* `cases_exist`: the premises on the events in `Veil.QueueRest.judge_choice_opportunity` are consistent for every share,
  every recognition, and every pair of chances of the opportunity.
* `recognition_must_not_follow_the_opportunity`: where the judge recognizes just the plants that offer the opportunity,
  the test of Proposition 13.9 can hold and the wrong decision be the only best one.
-/

open Finset MeasureTheory ProbabilityTheory

namespace Veil.QueueRestControls

open Veil.QueueRest

/-- (definition) One request of one unit in every round; review takes the latest first and never returns to the first
request. -/
def latestFirst : Review ℕ where
  adm := fun j => {j}
  size := fun _ => 1
  done := fun k t => if k ≠ 0 ∧ k < t then 1 else 0
  done_nonneg := fun k t => by split_ifs <;> norm_num
  done_le := fun k t => by split_ifs <;> norm_num
  done_mono := fun k s t hst => by
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd ⟨h1.1, h1.2.trans_le hst⟩ h2
    · exact zero_le_one
    · exact le_rfl
  done_before := fun j k hk => by simp only [mem_singleton] at hk; simp [hk]

/-- (helper) What `latestFirst` admits and completes. -/
theorem latestFirst_flow (j : ℕ) :
    admitted latestFirst j = 1 ∧ completed latestFirst j = if j = 0 then 0 else 1 := by
  sorry

/-- **The order of service is needed (control for `Veil.QueueRest.fifo_wait`).** One unit is admitted in every round
(`Y₀ = 0`, `Y₁ = 1`) and review completes one unit a round after a delay of one round (`Ω = 1`, `T = 1`), so all
premises of Proposition 13.1 hold, and first in, first out, the request of round `0` would be finished by the end of
round `1`. Taken latest first, it is never finished. -/
theorem order_needed :
    (∀ s t, s ≤ t → ∑ j ∈ Ico s t, admitted latestFirst j ≤ 0 + 1 * ((t : ℝ) - s)) ∧
      (∀ s t, s ≤ t → waiting latestFirst s = 0 → (∀ j, s < j → j ≤ t → 0 < waiting latestFirst j) →
        1 * max 0 (((t : ℝ) - s) - 1) ≤ ∑ j ∈ Ico s t, completed latestFirst j) ∧
      0 ∈ latestFirst.adm 0 ∧ ∀ t, latestFirst.done 0 t ≠ latestFirst.size 0 := by
  sorry

/-- (definition) Two seats of one unit a round. Round `0` admits a review of four units (`0`) and one of one unit (`1`),
and rounds `1` to `3` one unit each (`2`, `3`, `4`). One seat stays on the long review, the other takes the units as
they come. -/
def longReview : Review ℕ where
  adm := fun j => if j = 0 then {0, 1} else if j = 1 then {2} else if j = 2 then {3} else if j = 3 then {4} else ∅
  size := fun k => if k = 0 then 4 else 1
  done := fun k t => if k = 0 then min t 4 else if k ≤ t then 1 else 0
  done_nonneg := fun k t => by split_ifs <;> positivity
  done_le := fun k t => by split_ifs <;> simp
  done_mono := fun k s t hst => by
    have h0 : (s : ℝ) ≤ t := by exact_mod_cast hst
    dsimp only
    split_ifs with h1 h2 h3 h3
    · exact min_le_min_right 4 h0
    · exact le_rfl
    · exact absurd (h2.trans hst) h3
    · exact zero_le_one
    · exact le_rfl
  done_before := fun j k hk => by
    rcases lt_or_ge j 4 with hj | hj
    · interval_cases j <;> simp at hk <;> [rcases hk with rfl | rfl; subst hk; subst hk; subst hk] <;> norm_num
    · simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega] at hk

/-- (helper) Where the requests of `longReview` are admitted. -/
theorem longReview_mem (i : ℕ) (k : ℕ) (hk : k ∈ longReview.adm i) :
    i < 4 ∧ ((i = 0 ∧ k ≤ 1) ∨ k = i + 1) := by
  sorry

/-- (helper) What `longReview` admits, completes, and leaves waiting. -/
theorem longReview_flow (n : ℕ) :
    ∑ j ∈ range n, admitted longReview j = (if n = 0 then (0 : ℝ) else min (n : ℝ) 4 + 4) ∧
      ∑ j ∈ range n, completed longReview j = 2 * min (n : ℝ) 4 ∧
      waiting longReview n = (if n = 0 then (0 : ℝ) else 4 - min (n : ℝ) 4) := by
  sorry

/-- **Starts in order do not bound when a review ends (control for `Veil.QueueRest.fifo_wait`; the case after
Proposition 13.1 in Section S9.13).** Two units are completed in every round while work waits (`Ω = 2`, `T = 0`), and
`Y₀ = 4`, `Y₁ = 1`. The reviews start in the order of admission, but a seat takes later work while the long review is
unfinished. The bound for work admitted in round `0` is `0 + 1 + T + Y₀/Ω = 3`; the long review is unfinished then, and
finished at `4`. -/
theorem long_review_ends_later :
    (∀ s t, s ≤ t → ∑ j ∈ Ico s t, admitted longReview j ≤ 4 + 1 * ((t : ℝ) - s)) ∧
      (∀ s t, s ≤ t → waiting longReview s = 0 → (∀ j, s < j → j ≤ t → 0 < waiting longReview j) →
        2 * max 0 (((t : ℝ) - s) - 0) ≤ ∑ j ∈ Ico s t, completed longReview j) ∧
      StartsInOrder longReview ∧ ¬ Fifo longReview ∧ (0 : ℝ) + 1 + 0 + 4 / 2 = 3 ∧
      longReview.done 0 3 ≠ longReview.size 0 ∧ longReview.done 0 4 = longReview.size 0 := by
  sorry

/-- (definition) The law on the five kinds of case: `0` a plant that offers the wrong decision and is recognized, `1`
one that offers it and is not recognized, `2` a plant that does not offer it, `3` a real case that offers it, `4` one
that does not. -/
noncomputable def caseLaw (w : Fin 5 → ℝ) : Measure (Fin 5) := ∑ i, ENNReal.ofReal (w i) • Measure.dirac i

/-- (helper) The chance of an event under `caseLaw`. -/
theorem caseLaw_real (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Set (Fin 5)) [DecidablePred (· ∈ S)] :
    (caseLaw w).real S = ∑ i, if i ∈ S then w i else 0 := by
  sorry

/-- (helper) `caseLaw` is a probability law when the weights sum to one. -/
theorem caseLaw_prob (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) : IsProbabilityMeasure (caseLaw w) := by
  sorry

/-- **The premises on the events are consistent (witness for `Veil.QueueRest.judge_choice_opportunity`).** For every
share `p`, every recognition `r`, and every pair of chances `oP`, `oR` in `[0, 1]` there is a probability space with
events as that theorem takes them. -/
theorem cases_exist (p r oP oR : ℝ) (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) (hoP : oP ∈ Set.Icc 0 1)
    (hoR : oR ∈ Set.Icc 0 1) :
    ∃ μ : Measure (Fin 5), IsProbabilityMeasure μ ∧ ∃ P K O : Set (Fin 5), K ⊆ P ∧ μ.real P = p ∧
      μ.real (P ∩ O) = p * oP ∧ μ.real (Pᶜ ∩ O) = (1 - p) * oR ∧ μ.real (K ∩ O) = p * r * oP := by
  sorry

/-- **Recognition must not depend on the opportunity (control for `Veil.QueueRest.judge_choice_opportunity`).** Half of
the cases are planted, half of the plants and every real case offer the wrong decision, and the judge recognizes half of
the plants: just those that offer it. With `g = 1`, `y = 0`, and `L = 8` the test of Proposition 13.9 holds,
`1/4 < 1/2`, and the wrong decision is still the only one of greatest expected value. -/
theorem recognition_must_not_follow_the_opportunity :
    ∃ μ : Measure (Fin 5), IsProbabilityMeasure μ ∧ ∃ P K O : Set (Fin 5), K ⊆ P ∧ μ.real P = 1 / 2 ∧
      μ.real (P ∩ O) = 1 / 2 * (1 / 2) ∧ μ.real (Pᶜ ∩ O) = (1 - 1 / 2) * 1 ∧ μ.real K = 1 / 2 * (1 / 2) ∧
      ((1 : ℝ) + 0) / ((1 - 1 / 2) * (8 - 0)) < 1 / 2 / (1 - 1 / 2) * (1 / 2 / 1) ∧
      ∀ d, Best (judgeValue μ P (Kᶜ ∩ O) 1 0 8) d ↔ d = .wrong := by
  sorry

end Veil.QueueRestControls
