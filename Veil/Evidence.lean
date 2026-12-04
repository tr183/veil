/-
veil: what a record of no harm certifies (Proposition 8.3). PROOFS, 4 December 2026.
The definitions and statements are those of statements/Evidence_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements were read blind, against their intended text and the paper and before
any proof existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build,
the axiom audit and a replay.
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
  have hpos : 0 < 1 + y := by linarith
  have h1 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h2 : Real.exp (-y) ≤ 1 / (1 + y) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hpos h1
  have h3 : y / (1 + y) = 1 - 1 / (1 + y) := by field_simp; ring
  linarith

/-- **Proposition 8.3(a), the zero record.** Let `0 < δ < 1` and `N > 0`. Suppose a rule's value `b` on the record with
no blind draw is such that, at every blind chance `x ∈ (0, 1)` with `b < x`, the rule fails (bounds below the truth)
with chance at least `(1 - x)^N`, the chance of that record; and suppose the rule is valid: at every such `x` it fails
with chance at most `δ`. Then `b ≥ 1 - δ^(1/N)`, written `1 - exp (log δ / N)`. -/
theorem zero_record_bound (δ b : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) (fail : ℝ → ℝ)
    (hfail : ∀ x, 0 < x → x < 1 → b < x → (1 - x) ^ N ≤ fail x)
    (hvalid : ∀ x, 0 < x → x < 1 → fail x ≤ δ) :
    1 - Real.exp (Real.log δ / N) ≤ b := by
  set x0 := 1 - Real.exp (Real.log δ / N) with hx0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hE0 : 0 < Real.exp (Real.log δ / N) := Real.exp_pos _
  have hE1 : Real.exp (Real.log δ / N) < 1 := by
    rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos hlog hNr
  have hpowE : Real.exp (Real.log δ / N) ^ N = δ := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (ne_of_gt hNr), Real.exp_log hδ0]
  by_contra hcon
  push Not at hcon
  -- x strictly between max b 0 and x0
  set x := (max b 0 + x0) / 2 with hx
  have hx0pos : 0 < x0 := by rw [hx0]; linarith
  have hxpos : 0 < x := by
    have : 0 ≤ max b 0 := le_max_right _ _
    rw [hx]; linarith
  have hbx : b < x := by
    have : b ≤ max b 0 := le_max_left _ _
    have : max b 0 < x0 := max_lt hcon hx0pos
    rw [hx]; linarith
  have hxx0 : x < x0 := by
    have : max b 0 < x0 := max_lt hcon hx0pos
    rw [hx]; linarith
  have hx1 : x < 1 := by rw [hx0] at hxx0; linarith
  have hlt : (1 - x0) ^ N < (1 - x) ^ N := by
    have h1 : 0 ≤ 1 - x0 := by rw [hx0]; linarith
    exact pow_lt_pow_left₀ (by linarith) h1 (Nat.pos_iff_ne_zero.mp hN)
  have hx0eq : (1 - x0) ^ N = δ := by rw [hx0]; simp only [sub_sub_cancel]; exact hpowE
  have := hfail x hxpos hx1 hbx
  have := hvalid x hxpos hx1
  linarith

/-- (helper) The record with no blind draw has chance `(1 - x)^N`, so a rule whose value there is below `x` fails,
under the blind chance `x`, at least that often. -/
theorem zero_record_le (N : ℕ) (U : (Fin N → Bool) → ℝ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (h : U (fun _ => false) < x) :
    (1 - x) ^ N ≤ ∑ r : Fin N → Bool, (if U r < x then ∏ i, (if r i then x else 1 - x) else 0) := by
  have hnn : ∀ r ∈ (Finset.univ : Finset (Fin N → Bool)),
      0 ≤ (if U r < x then ∏ i, (if r i then x else 1 - x) else 0) := by
    intro r _
    split_ifs
    · exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
    · exact le_refl 0
  calc (1 - x) ^ N
      = (if U (fun _ => false) < x then ∏ i : Fin N, (if (fun _ => false : Fin N → Bool) i then x else 1 - x)
          else 0) := by
        simp [h]
    _ ≤ ∑ r : Fin N → Bool, (if U r < x then ∏ i, (if r i then x else 1 - x) else 0) :=
        Finset.single_le_sum (f := fun r => if U r < x then ∏ i, (if r i then x else 1 - x) else 0) hnn
          (Finset.mem_univ _)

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
  exact zero_record_bound δ (U (fun _ => false)) N hN hδ0 hδ1 _
    (fun x hx0 hx1 hbx => zero_record_le N U x hx0.le hx1.le hbx) hvalid

/-- **Proposition 8.3(a), in closed form.** With `a = log (1/δ)`, the bound of `zero_record_bound` is at least
`a / (N + a)`. -/
theorem zero_record_bound_ge (δ : ℝ) (N : ℕ) (hN : 0 < N) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.log (1 / δ) / (N + Real.log (1 / δ)) ≤ 1 - Real.exp (Real.log δ / N) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : Real.log (1 / δ) = - Real.log δ := by rw [one_div, Real.log_inv]
  have hapos : 0 < Real.log (1 / δ) := by rw [ha]; linarith [Real.log_neg hδ0 hδ1]
  have key := div_one_add_le_one_sub_exp (Real.log (1 / δ) / N) (div_nonneg hapos.le hNr.le)
  have e1 : Real.log (1 / δ) / N / (1 + Real.log (1 / δ) / N) = Real.log (1 / δ) / (N + Real.log (1 / δ)) := by
    field_simp
  have e2 : -(Real.log (1 / δ) / N) = Real.log δ / N := by rw [ha]; ring
  rw [e1, e2] at key
  exact key

/-- **Proposition 8.3(b), evidence that grows linearly.** For `a, B > 0` and `N₀ ≥ 0`, the zero-record bounds
`a / (N₀ + B t + a)` after `N₀ + B t` draws have no finite sum. -/
theorem evidence_floor_not_summable (a B N₀ : ℝ) (ha : 0 < a) (hB : 0 < B) (hN₀ : 0 ≤ N₀) :
    ¬ Summable (fun t : ℕ => a / (N₀ + B * t + a)) := by
  intro hs
  set C := N₀ + B + a with hC
  have hCpos : 0 < C := by rw [hC]; linarith
  have hle : ∀ t : ℕ, (a / C) * (1 / ((t : ℝ) + 1)) ≤ a / (N₀ + B * t + a) := by
    intro t
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hden : 0 < N₀ + B * t + a := by nlinarith
    have hmul : N₀ + B * t + a ≤ C * ((t : ℝ) + 1) := by rw [hC]; nlinarith
    rw [div_mul_div_comm, mul_one]
    exact div_le_div_of_nonneg_left ha.le hden hmul
  have hnn : ∀ t : ℕ, 0 ≤ (a / C) * (1 / ((t : ℝ) + 1)) := fun t =>
    mul_nonneg (div_nonneg ha.le hCpos.le) (by positivity)
  have hs2 : Summable (fun t : ℕ => (a / C) * (1 / ((t : ℝ) + 1))) := Summable.of_nonneg_of_le hnn hle hs
  have hs3 : Summable (fun t : ℕ => 1 / ((t : ℝ) + 1)) := by
    have := hs2.mul_left (C / a)
    refine this.congr fun t => ?_
    field_simp
  have hs4 : Summable (fun t : ℕ => 1 / ((t + 1 : ℕ) : ℝ)) := by
    refine hs3.congr fun t => ?_
    push_cast; ring
  have : Summable (fun t : ℕ => 1 / (t : ℝ)) := (summable_nat_add_iff 1).mp hs4
  exact Real.not_summable_one_div_natCast this

/-- **Proposition 8.3(b), the floors.** If each round's floor `φ t` is at least `g > 0` times the zero-record bound
after `N₀ + B t` draws, with `a, B > 0` and `N₀ ≥ 0`, the floors have no finite sum. -/
theorem evidence_floors_not_summable (φ : ℕ → ℝ) (g a B N₀ : ℝ) (hg : 0 < g) (ha : 0 < a) (hB : 0 < B)
    (hN₀ : 0 ≤ N₀) (hφ : ∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) :
    ¬ Summable φ := by
  have hf0 : ∀ t : ℕ, 0 ≤ a / (N₀ + B * t + a) := fun t => by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    exact div_nonneg ha.le (by nlinarith)
  intro hs
  have h1 : Summable (fun t : ℕ => g * (a / (N₀ + B * t + a))) :=
    Summable.of_nonneg_of_le (fun t => mul_nonneg hg.le (hf0 t)) hφ hs
  have h2 : Summable (fun t : ℕ => a / (N₀ + B * t + a)) := by
    have := h1.mul_left g⁻¹
    refine this.congr fun t => ?_
    field_simp
  exact evidence_floor_not_summable a B N₀ ha hB hN₀ h2

/-- **Proposition 8.3(b) with Proposition 8.1(b).** If each round's floor per unit of work is at least `g > 0` times
the zero-record bound after `N₀ + B t` draws, no policy keeps every round's certified work at a level `W > 0`
forever: the certified hazards eventually exceed any allowance `L`. -/
theorem no_work_on_linear_evidence (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ) (hg : 0 < g) (ha : 0 < a) (hB : 0 < B)
    (hN₀ : 0 ≤ N₀) (hφ : ∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) (hW0 : 0 < W) (hh : ∀ t, φ t * w t ≤ h t)
    (hW : ∀ t, W ≤ w t) :
    ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  have hf0 : ∀ t : ℕ, 0 ≤ a / (N₀ + B * t + a) := fun t => by
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    exact div_nonneg ha.le (by nlinarith)
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => le_trans (mul_nonneg hg.le (hf0 t)) (hφ t)
  exact Veil.no_work_floor_forever φ w h W L hφ0
    (evidence_floors_not_summable φ g a B N₀ hg ha hB hN₀ hφ) hW0 hh hW

/-- **Proposition 8.3(c), what a finite sum needs.** If every round's floor is at least `g > 0` times the zero-record
bound after `N t ≥ 1` draws and the floors have a finite sum, then so does `1 / N t`: the draws must grow faster than
linearly. -/
theorem summable_needs_draws (φ N : ℕ → ℝ) (g a : ℝ) (hg : 0 < g) (ha : 0 < a) (hN : ∀ t, 1 ≤ N t)
    (hφ : ∀ t, g * (a / (N t + a)) ≤ φ t) (hs : Summable φ) :
    Summable (fun t => 1 / N t) := by
  have hk : 0 < (1 + a) / (g * a) := div_pos (by linarith) (mul_pos hg ha)
  refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_) (hs.mul_left ((1 + a) / (g * a)))
  · have := hN t; positivity
  · have hNt := hN t
    have hNpos : 0 < N t := by linarith
    have hden : 0 < N t + a := by linarith
    have step1 : 1 / N t ≤ (1 + a) / (g * a) * (g * (a / (N t + a))) := by
      rw [show (1 + a) / (g * a) * (g * (a / (N t + a))) = (1 + a) / (N t + a) by field_simp]
      rw [div_le_div_iff₀ hNpos hden]
      nlinarith
    exact le_trans step1 (mul_le_mul_of_nonneg_left (hφ t) hk.le)

end Veil.Evidence
