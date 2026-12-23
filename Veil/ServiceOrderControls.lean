/-
veil: release 55, negative controls for `Veil.ServiceOrder` (Section 13). PROOFS, 22 December 2026.
The statements are those of statements/ServiceOrderControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with `sorry`.
-/
import Mathlib
import Veil.ServiceOrder

/-!
# Veil.ServiceOrderControls: negative controls for `Veil.ServiceOrder`

Each control drops a premise of Proposition 13.5 on one seat, where even the printed bound `(b + Y0) / r` holds
(`one_seat_first_class`), and keeps the others: no later class may start while the first one waits; no seat may stand
idle while a review waits; and work must not arrive faster than it is done.
-/

open Finset
open Veil.ServiceOrder

namespace Veil.ServiceOrderControls

/-- **Later classes must yield.** One seat of rate `1` works on a later class's review until `1`; an urgent review of size
`1` comes at `1/2`; at `1` the seat starts another review of the later class. It never stands idle and never has more
than `1` in progress; the urgent review ends `5/2` after its admission, past the bound `(1 + 1) / 1`. -/
theorem first_class_needs_yield :
    ∃ P : Pool (Fin 3) (Fin 1), P.AtRate (fun _ => 1) ∧ P.Busy univ {1} ∧ P.InOrder {1} ∧
      (∀ σ, P.inProg univ {1} σ ≤ 1) ∧ (∀ s t, s ≤ t → P.arr {1} s t ≤ 1 + 0 * (t - s)) ∧
      P.stop 1 - P.adm 1 = 5 / 2 ∧ ¬ P.stop 1 - P.adm 1 ≤ (1 + 1) / 1 := by
  let adm : Fin 3 → ℝ := ![0, 1 / 2, 0]
  let start : Fin 3 → ℝ := ![0, 2, 1]
  let P := Pool.ofRate (fun _ : Fin 3 => (0 : Fin 1)) adm start (fun _ => 1) (fun _ => 1) (fun _ => one_pos)
    (by intro i; fin_cases i <;> norm_num [start, adm]) (fun _ => zero_le_one)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [start])
  have hP : P.AtRate fun _ => 1 := ofRate_atRate _ _ _ _ _ _ _ _ _
  have h2 : P.stop 1 - P.adm 1 = 5 / 2 := by
    change (2 : ℝ) + 1 / 1 - 1 / 2 = 5 / 2
    norm_num
  refine ⟨P, hP, ?_, ?_, fun σ => ?_, fun s t _ => ?_, h2, by rw [h2]; norm_num⟩
  · intro i hi x hx k _
    obtain rfl : i = 1 := by simpa using hi
    have a1 : (1 / 2 : ℝ) < x := hx.1
    have a2 : x < 2 := hx.2
    rcases le_total x 1 with h | h
    · refine ⟨0, Subsingleton.elim _ _, ?_, ?_⟩
      · change (0 : ℝ) ≤ x; linarith
      · change x ≤ 0 + 1 / 1; linarith
    · refine ⟨2, Subsingleton.elim _ _, h, ?_⟩
      change x ≤ 1 + 1 / 1; linarith
  · intro i hi j hj h
    obtain rfl : i = 1 := by simpa using hi
    obtain rfl : j = 1 := by simpa using hj
    exact le_rfl
  · have h3 := inProg_le P univ {1} (fun _ => 1) (fun _ => one_pos) hP 1 zero_le_one (fun i => by
      change start i + 1 / 1 - start i ≤ 1; norm_num) σ
    refine le_trans (le_of_eq ?_) (h3.trans (by norm_num))
    congr 1
    ext j; simp [Subsingleton.elim (P.seat j) 0]
  · rw [Pool.arr, sum_filter, sum_singleton]
    change (if _ then (1 : ℝ) else 0) ≤ _
    split_ifs <;> linarith

/-- **No seat may stand idle while a review waits.** One review of size `1`, admitted at `0`, is started at `5`, on a seat
that did nothing before. It ends `6` after its admission, past `(1 + 1) / 1`. -/
theorem first_class_needs_busy_seats :
    ∃ P : Pool (Fin 1) (Fin 1), P.AtRate (fun _ => 1) ∧ P.Yields univ univ ∧ P.InOrder univ ∧
      (∀ σ, P.inProg univ univ σ ≤ 1) ∧ (∀ s t, s ≤ t → P.arr univ s t ≤ 1 + 0 * (t - s)) ∧
      P.stop 0 - P.adm 0 = 6 ∧ ¬ P.stop 0 - P.adm 0 ≤ (1 + 1) / 1 := by
  let P := Pool.ofRate (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 0) (fun _ => 5) (fun _ => 1) (fun _ => 1)
    (fun _ => one_pos) (fun _ => by norm_num) (fun _ => zero_le_one) fun i j h => absurd (Subsingleton.elim i j) h
  have hP : P.AtRate fun _ => 1 := ofRate_atRate _ _ _ _ _ _ _ _ _
  have h2 : P.stop 0 - P.adm 0 = 6 := by
    change (5 : ℝ) + 1 / 1 - 0 = 6
    norm_num
  refine ⟨P, hP, fun _ _ j _ hj => absurd (mem_univ j) hj, fun i _ j _ _ => ?_, fun σ => ?_, fun s t _ => ?_, h2,
    by rw [h2]; norm_num⟩
  · rw [Subsingleton.elim i j]
  · have h3 := inProg_le P univ univ (fun _ => 1) (fun _ => one_pos) hP 1 zero_le_one (fun i => by
      change (5 : ℝ) + 1 / 1 - 5 ≤ 1; norm_num) σ
    refine le_trans (le_of_eq ?_) (h3.trans (by norm_num))
    congr 1
    ext j; simp [Subsingleton.elim (P.seat j) 0]
  · rw [Pool.arr, sum_filter, Fin.sum_univ_one]
    change (if _ then (1 : ℝ) else 0) ≤ _
    split_ifs <;> linarith

/-- **Work must not arrive faster than it is done.** Reviews of size `2` come at `0`, `1`, `2`, and `3`, two units of work
a round to one seat of rate `1`, first in, first out. The last ends `5` after its admission, past the bound
`(2 + 2) / 1`; each further review would wait one round longer. -/
theorem first_class_needs_rate :
    ∃ P : Pool (Fin 4) (Fin 1), P.AtRate (fun _ => 1) ∧ P.Busy univ univ ∧ P.Yields univ univ ∧ P.InOrder univ ∧
      (∀ σ, P.inProg univ univ σ ≤ 2) ∧ (∀ s t, s ≤ t → P.arr univ s t ≤ 2 + 2 * (t - s)) ∧
      P.stop 3 - P.adm 3 = 5 ∧ ¬ P.stop 3 - P.adm 3 ≤ (2 + 2) / 1 := by
  let adm : Fin 4 → ℝ := ![0, 1, 2, 3]
  let start : Fin 4 → ℝ := ![0, 2, 4, 6]
  let P := Pool.ofRate (fun _ : Fin 4 => (0 : Fin 1)) adm start (fun _ => 2) (fun _ => 1) (fun _ => one_pos)
    (by intro i; fin_cases i <;> norm_num [start, adm]) (fun _ => zero_le_two)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [start])
  have hP : P.AtRate fun _ => 1 := ofRate_atRate _ _ _ _ _ _ _ _ _
  have h2 : P.stop 3 - P.adm 3 = 5 := by
    change (6 : ℝ) + 2 / 1 - 3 = 5
    norm_num
  refine ⟨P, hP, ?_, fun _ _ j _ hj => absurd (mem_univ j) hj, ?_, fun σ => ?_, fun s t hst => ?_, h2,
    by rw [h2]; norm_num⟩
  · intro i _ x hx k _
    have h3 : (0 : ℝ) < x ∧ x < 6 := by
      have a1 : adm i < x := hx.1
      have a2 : x < start i := hx.2
      revert a1 a2
      fin_cases i <;> intro a1 a2 <;> simp [adm, start] at a1 a2 <;> constructor <;> linarith
    rcases le_total x 2 with h | h
    · refine ⟨0, Subsingleton.elim _ _, h3.1.le, ?_⟩
      change x ≤ 0 + 2 / 1; linarith
    · rcases le_total x 4 with h' | h'
      · refine ⟨1, Subsingleton.elim _ _, h, ?_⟩
        change x ≤ 2 + 2 / 1; linarith
      · refine ⟨2, Subsingleton.elim _ _, h', ?_⟩
        change x ≤ 4 + 2 / 1; linarith
  · intro i _ j _ h
    change start i ≤ start j
    have h' : adm i < adm j := h
    revert h'
    fin_cases i <;> fin_cases j <;> norm_num [adm, start]
  · have h3 := inProg_le P univ univ (fun _ => 1) (fun _ => one_pos) hP 2 zero_le_two (fun i => by
      change start i + 2 / 1 - start i ≤ 2; linarith) σ
    refine le_trans (le_of_eq ?_) (h3.trans (by norm_num))
    congr 1
    ext j; simp [Subsingleton.elim (P.seat j) 0]
  · have h3 : P.arr univ s t = (if s ≤ 0 ∧ 0 ≤ t then 2 else 0) + (if s ≤ 1 ∧ 1 ≤ t then 2 else 0)
        + (if s ≤ 2 ∧ 2 ≤ t then 2 else 0) + (if s ≤ 3 ∧ 3 ≤ t then 2 else 0) := by
      rw [Pool.arr, sum_filter, Fin.sum_univ_four]; rfl
    rw [h3]
    split_ifs <;> (try casesm* _ ∧ _) <;> linarith

end Veil.ServiceOrderControls
