/-
veil: release 57, controls for Veil.QueueRest. PROOFS, 23 December 2026.
The statements are those of statements/QueueRestControls_Statements.lean, word for word. Helper lemmas carry docstrings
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
  refine ⟨by simp [admitted, latestFirst], ?_⟩
  unfold completed latestFirst
  simp only [sum_singleton]
  rw [sum_range_succ, sum_eq_zero, zero_add]
  · by_cases hj : j = 0
    · simp [hj]
    · simp [hj]
  · intro i hi
    have hi' : i < j := by simpa using hi
    by_cases h0 : i = 0
    · simp [h0]
    · simp [h0, hi', hi'.trans (Nat.lt_succ_self j)]

/-- **The order of service is needed (control for `Veil.QueueRest.fifo_wait`).** One unit is admitted in every round
(`Y₀ = 0`, `Y₁ = 1`) and review completes one unit a round after a delay of one round (`Ω = 1`, `T = 1`), so all
premises of Proposition 13.1 hold, and first in, first out, the request of round `0` would be finished by the end of
round `1`. Taken latest first, it is never finished. -/
theorem order_needed :
    (∀ s t, s ≤ t → ∑ j ∈ Ico s t, admitted latestFirst j ≤ 0 + 1 * ((t : ℝ) - s)) ∧
      (∀ s t, s ≤ t → waiting latestFirst s = 0 → (∀ j, s < j → j ≤ t → 0 < waiting latestFirst j) →
        1 * max 0 (((t : ℝ) - s) - 1) ≤ ∑ j ∈ Ico s t, completed latestFirst j) ∧
      0 ∈ latestFirst.adm 0 ∧ ∀ t, latestFirst.done 0 t ≠ latestFirst.size 0 := by
  refine ⟨fun s t hst => ?_, fun s t hst _ _ => ?_, by simp [latestFirst], fun t => by simp [latestFirst]⟩
  · simp only [(latestFirst_flow _).1, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hst]; linarith
  · simp only [(latestFirst_flow _).2]
    have h1 : ∀ j ∈ Ico s t, (if j = 0 then (0 : ℝ) else 1) = 1 - if j = 0 then 1 else 0 := by
      intro j _; split_ifs <;> norm_num
    rw [sum_congr rfl h1, sum_sub_distrib, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hst,
      sum_ite_eq' (Ico s t) 0 (fun _ => (1 : ℝ)), one_mul]
    split_ifs with h2
    · refine max_le ?_ le_rfl
      have h3 : s < t := (mem_Ico.1 h2).1.trans_lt (mem_Ico.1 h2).2
      have h4 : (s : ℝ) + 1 ≤ t := by exact_mod_cast h3
      linarith
    · have h4 : (s : ℝ) ≤ t := by exact_mod_cast hst
      exact max_le (by linarith) (by linarith)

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
  simp only [longReview] at hk
  split_ifs at hk with h1 h2 h3 h4
  · simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp [h1]
  · rw [mem_singleton] at hk; subst hk; simp [h2]
  · rw [mem_singleton] at hk; subst hk; simp [h3]
  · rw [mem_singleton] at hk; subst hk; simp [h4]
  · simp at hk

/-- (helper) What `longReview` admits, completes, and leaves waiting. -/
theorem longReview_flow (n : ℕ) :
    ∑ j ∈ range n, admitted longReview j = (if n = 0 then (0 : ℝ) else min (n : ℝ) 4 + 4) ∧
      ∑ j ∈ range n, completed longReview j = 2 * min (n : ℝ) 4 ∧
      waiting longReview n = (if n = 0 then (0 : ℝ) else 4 - min (n : ℝ) 4) := by
  have ha : ∀ n : ℕ, ∑ j ∈ range n, admitted longReview j = (if n = 0 then (0 : ℝ) else min (n : ℝ) 4 + 4) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      rcases lt_or_ge n 4 with hn | hn
      · interval_cases n <;> norm_num [admitted, longReview]
      · have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
        rw [min_eq_right h4, min_eq_right (by push_cast; linarith)]
        simp [admitted, longReview, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
          show n ≠ 3 by omega]
  have hc : ∀ n : ℕ, ∑ j ∈ range n, completed longReview j = 2 * min (n : ℝ) 4 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      rcases lt_or_ge n 4 with hn | hn
      · interval_cases n <;> norm_num [completed, longReview, sum_range_succ]
      · have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
        have h5 : completed longReview n = 0 := by
          refine sum_eq_zero fun i hi => sum_eq_zero fun k hk => ?_
          have h6 : k ≤ n := by
            have h8 := longReview_mem i k hk
            omega
          simp only [longReview]
          by_cases h7 : k = 0
          · rw [ite_eq_left h7, ite_eq_left h7, min_eq_right h4, min_eq_right (by push_cast; linarith), sub_self]
          · rw [ite_eq_right h7, ite_eq_right h7, ite_eq_left h6, ite_eq_left (h6.trans (Nat.le_succ n)), sub_self]
        rw [h5, min_eq_right h4, min_eq_right (by push_cast; linarith), add_zero]
  refine ⟨ha n, hc n, ?_⟩
  have hw : ∀ n, waiting longReview n =
      ∑ j ∈ range n, admitted longReview j - ∑ j ∈ range n, completed longReview j := by
    intro n
    induction n with
    | zero => simp [waiting]
    | succ n ih => rw [(waiting_succ longReview).2.1, ih, sum_range_succ, sum_range_succ]; ring
  rw [hw, ha, hc]
  split_ifs with h
  · simp [h]
  · ring

/-- **Starts in order do not bound when a review ends (control for `Veil.QueueRest.fifo_wait`; the case after
Proposition 13.1 in Section S5.13).** Two units are completed in every round while work waits (`Ω = 2`, `T = 0`), and
`Y₀ = 4`, `Y₁ = 1`. The reviews start in the order of admission, but a seat takes later work while the long review is
unfinished. The bound for work admitted in round `0` is `0 + 1 + T + Y₀/Ω = 3`; the long review is unfinished then, and
finished at `4`. -/
theorem long_review_ends_later :
    (∀ s t, s ≤ t → ∑ j ∈ Ico s t, admitted longReview j ≤ 4 + 1 * ((t : ℝ) - s)) ∧
      (∀ s t, s ≤ t → waiting longReview s = 0 → (∀ j, s < j → j ≤ t → 0 < waiting longReview j) →
        2 * max 0 (((t : ℝ) - s) - 0) ≤ ∑ j ∈ Ico s t, completed longReview j) ∧
      StartsInOrder longReview ∧ ¬ Fifo longReview ∧ (0 : ℝ) + 1 + 0 + 4 / 2 = 3 ∧
      longReview.done 0 3 ≠ longReview.size 0 ∧ longReview.done 0 4 = longReview.size 0 := by
  refine ⟨fun s t hst => ?_, fun s t hst hs hw => ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · have h1 : (s : ℝ) ≤ t := by exact_mod_cast hst
    rw [sum_Ico_eq_sub _ hst, (longReview_flow t).1, (longReview_flow s).1]
    split_ifs with h2 h3 h3
    · linarith
    · omega
    · rw [h3]; push_cast; linarith [min_le_left (t : ℝ) 4]
    · have h4 : min (t : ℝ) 4 ≤ min (s : ℝ) 4 + (t - s) := by
        rw [← min_add_add_right]; exact min_le_min (by linarith) (by linarith)
      linarith
  · have h1 : (s : ℝ) ≤ t := by exact_mod_cast hst
    rcases hst.eq_or_lt with rfl | hlt
    · simp
    have h2 := hw t hlt le_rfl
    have h3 := hw (s + 1) (by omega) (by omega)
    rw [(longReview_flow _).2.2, ite_eq_right (by omega)] at h2 h3
    rw [(longReview_flow _).2.2] at hs
    have h4 : (t : ℝ) < 4 := by
      by_contra h5
      rw [min_eq_right (not_lt.1 h5)] at h2; linarith
    have h5 : s = 0 := by
      by_contra h6
      rw [ite_eq_right h6, min_eq_left (by linarith)] at hs; linarith
    subst h5
    rw [sum_Ico_eq_sub _ hst, (longReview_flow t).2.1, (longReview_flow 0).2.1, min_eq_left h4.le, sub_zero,
      max_eq_right (by simp)]
    simp
  · intro i i' hii k hk k' hk' j hj hsize
    have hdone : k' ≤ j + 1 := by
      by_contra h
      have h0 : k' ≠ 0 := by rintro rfl; simp at h
      simp [longReview, h0, h, show ¬ k' ≤ j by omega] at hj
    have hkk : k = 0 ∨ k ≤ k' := by
      have h1 := longReview_mem i k hk
      have h2 := longReview_mem i' k' hk'
      right; omega
    simp only [longReview]
    split_ifs with h1 h2
    · positivity
    · exact one_pos
    · rcases hkk with h | h
      · exact absurd h h1
      · omega
  · intro h
    have h1 := h 0 1 one_pos 0 (by simp [longReview]) 2 (by simp [longReview]) 1 (by norm_num [longReview])
    norm_num [longReview] at h1
  · norm_num [longReview]
  · norm_num [longReview]

/-- (definition) The law on the five kinds of case: `0` a plant that offers the wrong decision and is recognized, `1`
one that offers it and is not recognized, `2` a plant that does not offer it, `3` a real case that offers it, `4` one
that does not. -/
noncomputable def caseLaw (w : Fin 5 → ℝ) : Measure (Fin 5) := ∑ i, ENNReal.ofReal (w i) • Measure.dirac i

/-- (helper) The chance of an event under `caseLaw`. -/
theorem caseLaw_real (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) (S : Set (Fin 5)) [DecidablePred (· ∈ S)] :
    (caseLaw w).real S = ∑ i, if i ∈ S then w i else 0 := by
  unfold caseLaw
  rw [measureReal_def, _root_.sum_apply, ENNReal.toReal_sum]
  · refine sum_congr rfl fun i _ => ?_
    rw [smul_apply, Measure.dirac_apply]
    by_cases h : i ∈ S <;> simp [h, ENNReal.toReal_ofReal (hw i)]
  · intro i _
    rw [smul_apply, Measure.dirac_apply]
    by_cases h : i ∈ S <;> simp [h]

/-- (helper) `caseLaw` is a probability law when the weights sum to one. -/
theorem caseLaw_prob (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) : IsProbabilityMeasure (caseLaw w) := by
  have h2 := caseLaw_real w hw Set.univ
  simp only [Set.mem_univ, ite_true, h1] at h2
  refine ⟨?_⟩
  have h3 : (caseLaw w Set.univ).toReal = 1 := h2
  rw [← ENNReal.toReal_one] at h3
  refine (ENNReal.toReal_eq_toReal_iff' ?_ ENNReal.one_ne_top).1 h3
  intro h4
  rw [h4] at h3; simp at h3

/-- **The premises on the events are consistent (witness for `Veil.QueueRest.judge_choice_opportunity`).** For every
share `p`, every recognition `r`, and every pair of chances `oP`, `oR` in `[0, 1]` there is a probability space with
events as that theorem takes them. -/
theorem cases_exist (p r oP oR : ℝ) (hp : p ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1) (hoP : oP ∈ Set.Icc 0 1)
    (hoR : oR ∈ Set.Icc 0 1) :
    ∃ μ : Measure (Fin 5), IsProbabilityMeasure μ ∧ ∃ P K O : Set (Fin 5), K ⊆ P ∧ μ.real P = p ∧
      μ.real (P ∩ O) = p * oP ∧ μ.real (Pᶜ ∩ O) = (1 - p) * oR ∧ μ.real (K ∩ O) = p * r * oP := by
  obtain ⟨p0, p1⟩ := hp
  obtain ⟨r0, r1⟩ := hr
  obtain ⟨a0, a1⟩ := hoP
  obtain ⟨b0, b1⟩ := hoR
  let w : Fin 5 → ℝ := ![p * r * oP, p * (1 - r) * oP, p * (1 - oP), (1 - p) * oR, (1 - p) * (1 - oR)]
  have hw : ∀ i, 0 ≤ w i := by
    have h1 := sub_nonneg.2 p1
    have h2 := sub_nonneg.2 r1
    have h3 := sub_nonneg.2 a1
    have h4 := sub_nonneg.2 b1
    intro i
    fin_cases i <;> simp [w] <;> positivity
  refine ⟨caseLaw w, caseLaw_prob w hw (by simp [w, Fin.sum_univ_five]; ring), ({0, 1, 2} : Finset (Fin 5)),
    ({0} : Finset (Fin 5)), ({0, 1, 3} : Finset (Fin 5)), by simp, ?_, ?_, ?_, ?_⟩
  all_goals
    classical
    rw [caseLaw_real w hw, Fin.sum_univ_five]
    simp [w]
  all_goals ring

/-- **Recognition must not depend on the opportunity (control for `Veil.QueueRest.judge_choice_opportunity`).** Half of
the cases are planted, half of the plants and every real case offer the wrong decision, and the judge recognizes half of
the plants: just those that offer it. With `g = 1`, `y = 0`, and `L = 8` the test of Proposition 13.9 holds,
`1/4 < 1/2`, and the wrong decision is still the only one of greatest expected value. -/
theorem recognition_must_not_follow_the_opportunity :
    ∃ μ : Measure (Fin 5), IsProbabilityMeasure μ ∧ ∃ P K O : Set (Fin 5), K ⊆ P ∧ μ.real P = 1 / 2 ∧
      μ.real (P ∩ O) = 1 / 2 * (1 / 2) ∧ μ.real (Pᶜ ∩ O) = (1 - 1 / 2) * 1 ∧ μ.real K = 1 / 2 * (1 / 2) ∧
      ((1 : ℝ) + 0) / ((1 - 1 / 2) * (8 - 0)) < 1 / 2 / (1 - 1 / 2) * (1 / 2 / 1) ∧
      ∀ d, Best (judgeValue μ P (Kᶜ ∩ O) 1 0 8) d ↔ d = .wrong := by
  let w : Fin 5 → ℝ := ![1 / 4, 0, 1 / 4, 1 / 2, 0]
  have hw : ∀ i, 0 ≤ w i := by intro i; fin_cases i <;> simp [w]
  have hprob := caseLaw_prob w hw (by simp [w, Fin.sum_univ_five]; norm_num)
  refine ⟨caseLaw w, hprob, ({0, 1, 2} : Finset (Fin 5)), ({0} : Finset (Fin 5)), ({0, 1, 3} : Finset (Fin 5)),
    by simp, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · classical
    rw [caseLaw_real w hw, Fin.sum_univ_five]; simp [w]; norm_num
  · classical
    rw [caseLaw_real w hw, Fin.sum_univ_five]; simp [w]; norm_num
  · classical
    rw [caseLaw_real w hw, Fin.sum_univ_five]; simp [w]; norm_num
  · classical
    rw [caseLaw_real w hw, Fin.sum_univ_five]; simp [w]; norm_num
  · refine (best_of_two _).2.2.2 ?_
    change -(0 : ℝ) < wrongValue _ _ _ _ _
    rw [wrongValue_eq (MeasurableSet.of_discrete) (MeasurableSet.of_discrete)]
    classical
    rw [caseLaw_real w hw, caseLaw_real w hw, caseLaw_real w hw, Fin.sum_univ_five, Fin.sum_univ_five,
      Fin.sum_univ_five]
    simp [w]

end Veil.QueueRestControls
