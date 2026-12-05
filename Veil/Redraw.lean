/-
veil: bounds stated as equalities, and a bound that is per identity (Proposition 7.8(1); Proposition 7.15 and the exit rule). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Redraw_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
Proposition 7.8(1) takes draws that pass "with chance at most `ῑ`" and concludes an escape chance equal to
`1 − (1 − ῑ)^(r+1)`. Under an upper bound the conclusion is an upper bound; it is an equality exactly when every draw
passes with chance `ῑ`. `Veil.Panels` states the exact form and the bound apart (`redraw_escape_eq`, `redraw_escape_le`,
`first_draw_le`); this module adds the characterization of equality and the control. `indepLaw` repeats the definition
of `Veil.Panels.indepLaw`, so that this module stands alone.
The second part is arithmetic for Appendix A's wording: a bound of `ε` on each identity's chance of a wrongful finding
is not a bound of `ε` on a person who holds several identities in turn.
-/
import Mathlib

open scoped BigOperators

namespace Veil.Redraw

/-- The chance of the pattern `ω` of passes when `n` draws pass independently, draw `i` with chance `p i`. (The
definition of `Veil.Panels.indepLaw`, repeated.) -/
noncomputable def indepLaw {n : ℕ} (p : Fin n → ℝ) (ω : Fin n → Bool) : ℝ :=
  ∏ i, if ω i = true then p i else 1 - p i

/-! ## Proposition 7.8(1): an upper bound, and when it is attained -/

/-- (helper) The patterns' chances add up to one, for every real `p`. -/
theorem indep_total (n : ℕ) (p : Fin n → ℝ) : ∑ ω : Fin n → Bool, indepLaw p ω = 1 := by
  unfold indepLaw
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if b = true then p i else 1 - p i)]
  simp

/-- (helper) The escape chance in closed form: at least one of `n` independent draws passes with chance
`1 − Π_i (1 − p i)`. -/
theorem escape_eq (n : ℕ) (p : Fin n → ℝ) :
    ∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) = 1 - ∏ i, (1 - p i) := by
  have hsplit : ∀ ω : Fin n → Bool, (if ∃ i, ω i = true then indepLaw p ω else 0) =
      indepLaw p ω - (if ω = fun _ => false then indepLaw p ω else 0) := by
    intro ω
    by_cases h : ∃ i, ω i = true
    · have hne : ω ≠ fun _ => false := by
        obtain ⟨i, hi⟩ := h
        intro he
        rw [he] at hi
        exact absurd hi (by simp)
      simp [h, hne]
    · have he : ω = fun _ => false := by
        funext i
        by_contra hc
        exact h ⟨i, by simpa using hc⟩
      subst he
      simp
  rw [Finset.sum_congr rfl (fun ω _ => hsplit ω), Finset.sum_sub_distrib, indep_total, Finset.sum_ite_eq']
  simp [indepLaw]

/-- **Proposition 7.8(1), equality exactly when attained.** Let `r + 1` draws pass independently, draw `i` with chance
`p i ≤ ῑ`, with `ῑ < 1`, and let the protocol execute a passing draw whenever one passes. The escape chance equals
`1 − (1 − ῑ)^(r+1)` exactly when every draw passes with chance `ῑ`. -/
theorem redraw_eq_iff_attained (r : ℕ) (p : Fin (r + 1) → ℝ) (ι : ℝ) (hp : ∀ i, p i ≤ ι) (hι : ι < 1) :
    ∑ ω, (if ∃ i, ω i = true then indepLaw p ω else 0) = 1 - (1 - ι) ^ (r + 1) ↔ ∀ i, p i = ι := by
  rw [escape_eq]
  have h1 : 0 < 1 - ι := by linarith
  constructor
  · intro heq
    have hprod : ∏ i : Fin (r + 1), (1 - p i) = (1 - ι) ^ (r + 1) := by linarith
    by_contra hne
    rw [not_forall] at hne
    obtain ⟨j, hj⟩ := hne
    have hjlt : 1 - ι < 1 - p j := by linarith [lt_of_le_of_ne (hp j) hj]
    have hA : 0 < ∏ _i ∈ Finset.univ.erase j, (1 - ι) := Finset.prod_pos fun i _ => h1
    have hAB : ∏ _i ∈ Finset.univ.erase j, (1 - ι) ≤ ∏ i ∈ Finset.univ.erase j, (1 - p i) :=
      Finset.prod_le_prod₀ (fun i _ => h1.le) (fun i _ => by linarith [hp i])
    have e1 := Finset.mul_prod_erase Finset.univ (fun i => 1 - p i) (Finset.mem_univ j)
    have e2 := Finset.mul_prod_erase Finset.univ (fun _ : Fin (r + 1) => 1 - ι) (Finset.mem_univ j)
    have e3 : ∏ _i : Fin (r + 1), (1 - ι) = (1 - ι) ^ (r + 1) := by simp
    beta_reduce at e1 e2
    have h2 := mul_lt_mul_of_pos_right hjlt hA
    have h3 := mul_le_mul_of_nonneg_left hAB (by linarith : 0 ≤ 1 - p j)
    linarith
  · intro hall
    simp [hall]

/-- **Negative control: draws that always fail.** Two independent draws that never pass meet the premise "at most
`1/10`", and the attempt escapes with chance `0`, not `1 − (1 − 1/10)^2 = 19/100`. -/
theorem redraw_failing_draws :
    ∑ ω : Fin 2 → Bool, (if ∃ i, ω i = true then indepLaw (fun _ : Fin 2 => (0 : ℝ)) ω else 0) = 0 ∧
      (1 : ℝ) - (1 - 1 / 10) ^ 2 = 19 / 100 := by
  refine ⟨?_, by norm_num⟩
  rw [escape_eq]
  simp

/-! ## A bound per identity is not a bound per person (Proposition 7.15; the exit rule) -/

/-- **Identities held in turn.** If each of `j ≥ 2` identities is found against wrongly with chance `ε ∈ (0, 1)`,
independently, the person who holds them in turn is found against with chance `1 − (1 − ε)^j`, which is above `ε` and at
most `j·ε`. -/
theorem renewal_exceeds_budget (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (j : ℕ) (hj : 2 ≤ j) :
    ε < 1 - (1 - ε) ^ j ∧ 1 - (1 - ε) ^ j ≤ j * ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 : 0 < 1 - ε := by linarith
  have hk : (1 - ε) ^ k ≤ 1 := pow_le_one₀ h1.le (by linarith)
  have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -ε) (2 + k)
  rw [show (1 + -ε) = 1 - ε by ring] at hb
  constructor
  · rw [pow_add]
    nlinarith [mul_pos h1 hε0, mul_nonneg (sq_nonneg (1 - ε)) (sub_nonneg.mpr hk)]
  · linarith

/-- **Identities held in turn, worked.** With a trial's wrongful chance `w = 1.376 × 10⁻⁴` and a cap of fifty trials,
one identity's bound is `50·w = 0.00688`. A person framed through `27` identities has a bound of `27·50·w`, which is
`0.19` to two decimals, and with independent identities a chance `1 − (1 − 50·w)^27` of `0.17`. -/
theorem worked_renewal (w : ℝ) (hw : w = 1376 / 10 ^ 7) :
    50 * w = 688 / 100000 ∧ |27 * (50 * w) - 19 / 100| ≤ 1 / 200 ∧
      |1 - (1 - 50 * w) ^ 27 - 17 / 100| ≤ 1 / 200 := by
  subst hw
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> norm_num
  · rw [abs_le]
    constructor <;> norm_num

end Veil.Redraw
