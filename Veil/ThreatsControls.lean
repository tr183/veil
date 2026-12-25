/-
veil: negative controls for `Veil.Threats`. PROOFS, 5 December 2026.
The statements are those of statements/ThreatsControls_Statements.lean, word for word. Helper lemmas carry
docstrings beginning `(helper)`. The statements file was made from this module by replacing each proof with
`sorry`. The proofs are checked here: the word-for-word check, a build, the axiom audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Threats

open scoped BigOperators
open Finset

namespace Veil.ThreatsControls

open Veil.Kernel (Params capCost)
open Veil.Threats

/-! ### Proposition 5.6 -/

/-- Rates alone do not bound the assignment's failure by the same number: with `100` equally likely cases and two
procedures each of rate `1/100`, the assignment of `worked_assignment` fails with chance `2/100 > 1/100`. -/
theorem marginal_not_enough :
    ¬ ∀ (P : Fin 100 → ℚ) (π : Fin 100 → Fin 2) (f : Fin 2 → Fin 100 → Bool),
      (∀ k, rate P f k ≤ 1 / 100) → failChance P id π f ≤ 1 / 100 := by
  intro h
  have hw := worked_assignment
  simp only at hw
  obtain ⟨h0, h1, hF, -, -⟩ := hw
  have := h (fun _ => 1 / 100) (fun x : Fin 100 => if x.val = 0 then 0 else 1)
    (fun (k : Fin 2) (x : Fin 100) => decide (x.val = k.val)) (Fin.forall_fin_two.mpr ⟨h0.le, h1.le⟩)
  rw [hF] at this
  norm_num at this

/-- (helper) Over `100` equally likely cases observed exactly, every observed value has chance `1/100`. -/
lemma obsChance_uniform (v : Fin 100) : obsChance (fun _ : Fin 100 => (1 : ℚ) / 100) id v = 1 / 100 := by
  unfold obsChance
  simp only [id, Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]

/-- `fail_le_strata` needs the selected procedure's chance of failure given each observed value: its rate on the whole
population, put in its place, does not bound the assignment (the worked example: `Σ_v (1/100)(1/100) = 1/100`, while
the assignment fails with chance `2/100`). -/
theorem strata_need_conditional :
    ¬ ∀ (P : Fin 100 → ℚ) (π : Fin 100 → Fin 2) (f : Fin 2 → Fin 100 → Bool), (∀ x, 0 ≤ P x) →
      failChance P id π f ≤ ∑ v, obsChance P id v * rate P f (π v) := by
  intro h
  have hw := worked_assignment
  simp only at hw
  obtain ⟨h0, h1, hF, -, -⟩ := hw
  have := h (fun _ => 1 / 100) (fun x : Fin 100 => if x.val = 0 then 0 else 1)
    (fun (k : Fin 2) (x : Fin 100) => decide (x.val = k.val))
    (fun _ => by norm_num)
  rw [hF] at this
  have hr : ∀ v : Fin 100, obsChance (fun _ : Fin 100 => (1 : ℚ) / 100) id v *
      rate (fun _ => 1 / 100) (fun (k : Fin 2) (x : Fin 100) => decide (x.val = k.val))
        (if v.val = 0 then 0 else 1) = 1 / 100 * (1 / 100) := by
    intro v
    rw [obsChance_uniform]
    split_ifs
    · rw [h0]
    · rw [h1]
  simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  norm_num at this

/-- `rates_do_not_bound` needs `K·r ≤ 1`: with two procedures of rate `1`, no law of total weight `1` has an
assignment failing with chance `2`, since the failure chance is at most the total weight. -/
theorem rates_do_not_bound_needs_hKr :
    ¬ ∀ (K : ℕ), 0 < K → ∀ r : ℚ, 0 ≤ r →
      ∃ (N : ℕ) (P : Fin N → ℚ) (π : Fin N → Fin K) (f : Fin K → Fin N → Bool),
        (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1 ∧ (∀ k, rate P f k = r) ∧ failChance P id π f = K * r := by
  intro h
  obtain ⟨N, P, π, f, hP, hP1, -, hF⟩ := h 2 (by norm_num) 1 (by norm_num)
  have : failChance P id π f ≤ 1 := by
    rw [← hP1]
    unfold failChance
    exact Finset.sum_le_sum fun x _ => by simpa using mul_le_mul_of_nonneg_left (ind_le_one _) (hP x)
  rw [hF] at this
  norm_num at this

/-! ### Proposition 12.16 -/

/-- Feasibility is not service: in the worked example (three parties demanding `4`, `m = 1`, `c = 3`, `u p = 1`,
allotment `12`) the cap `1` passes the kernel's check and is not owed. -/
theorem feasible_not_owed :
    ¬ ∀ (P : Params 3) (a : ℕ) (D : Fin 3 → ℕ) (θ : ℕ), capCost P θ D ≤ a → Owed P a D θ := by
  intro h
  have hw := worked_service
  simp only at hw
  obtain ⟨-, h1, -, hno, -⟩ := hw
  exact hno (h _ _ _ _ h1)

/-- `fits_below_of_monotone` needs the cost nondecreasing: with `K 1 = 5`, `K t = 0` otherwise, allotment `0` and one
party demanding `2`, `θ_K = 2`, and the cap `1 ≤ θ_K` does not fit. -/
theorem fits_below_needs_hK :
    ¬ ∀ (K : ℕ → ℕ) (a : ℕ), K 0 ≤ a → ∀ (D : Fin 1 → ℕ) (θ : ℕ), θ ≤ owedCapOf K a D → K θ ≤ a := by
  intro h
  have := h (fun t => if t = 1 then 5 else 0) 0 (by decide) (fun _ => 2) 1 (by decide)
  revert this
  decide

/-- `owed_iff_of_monotone` needs the cost nondecreasing: with the same cost, the cap `0` is owed (it fits and `1`
does not), and it serves the party `0` in place of the `2` that `θ_K` serves. -/
theorem owed_iff_needs_hK :
    ¬ ∀ (K : ℕ → ℕ) (a : ℕ) (D : Fin 1 → ℕ) (θ : ℕ),
      OwedOf K a D θ ↔ K θ ≤ a ∧ ∀ p, min (D p) θ = min (D p) (owedCapOf K a D) := by
  intro h
  have := ((h (fun t => if t = 1 then 5 else 0) 0 (fun _ => 2) 0).mp ⟨by decide, Or.inr (by decide)⟩).2 0
  revert this
  decide

/-! ### Proposition 12.17 -/

/-- Under the step test no bound on the fall holds: for no `B` do all versions passing it by ordinary approval stay
within `B` of `95`. -/
theorem step_test_no_bound :
    ¬ ∃ B : ℚ, ∀ (n : ℕ) (f : ℕ → ℚ), f 0 = 95 → StepTest (fun i => i = 0) 1 f n → 95 - B ≤ f n := by
  rintro ⟨B, hB⟩
  obtain ⟨n, f, hf0, hT, hlt⟩ := step_test_unbounded 95 1 one_pos B
  have := hB n f hf0 hT
  linarith

/-- `settlement_floor` needs `G ≥ 0`: with `G = -1`, version `0` alone, the settlement test holds vacuously and
`f 0 ≥ f 0 + 1` fails. -/
theorem settlement_floor_needs_hG :
    ¬ ∀ (G : ℚ) (f : ℕ → ℚ) (n : ℕ), SettlementTest (fun i => i = 0) G f n →
      ∀ i ≤ n, f (lastSettlement (fun i => i = 0) i) - G ≤ f i := by
  intro h
  have := h (-1) (fun _ => 0) 0 (fun i h1 h2 _ => by omega) 0 le_rfl
  norm_num at this

/-- `settlement_total` needs `G ≥ 0`: with `G = -1`, version `0` alone, `f 0 ≥ f 0 + 1` fails. -/
theorem settlement_total_needs_hG :
    ¬ ∀ (G : ℚ) (f : ℕ → ℚ) (n : ℕ), SettlementTest (fun i => i = 0) G f n →
      f 0 - G - ∑ j ∈ (Finset.Icc 1 n).filter (fun i => i = 0), explicitFall (fun i => i = 0) f j ≤ f n := by
  intro h
  have := h (-1) (fun _ => 0) 0 (fun i h1 h2 _ => by omega)
  norm_num at this

/-! ### Proposition S10.6 -/

/-- A higher rate among applicants does not give higher access: in the worked example's second group, the rate rises
from `40/50` to `18/20` while access falls from `40/50` to `18/50`. -/
theorem applicant_rate_not_access :
    ¬ ∀ (N A₁ S₁ A₂ S₂ : ℕ), (S₁ : ℚ) / A₁ < (S₂ : ℚ) / A₂ → (S₁ : ℚ) / N ≤ (S₂ : ℚ) / N := by
  intro h
  have := h 50 50 40 20 18 (by norm_num)
  norm_num at this

/-- `access_split` needs `A > 0`: with no applicant and one served (`S ≤ A` not assumed), `1/1 ≠ (0/1)·(1/0)`. -/
theorem access_split_needs_hA :
    ¬ ∀ (N A S : ℕ), 0 < N → (S : ℚ) / N = ((A : ℚ) / N) * ((S : ℚ) / A) := by
  intro h
  have := h 1 0 1 one_pos
  norm_num at this

/-- `access_lower` needs `r ≥ 0`: with `α = r = -1` and nobody served, `α·r = 1 > 0`. -/
theorem access_lower_needs_hr0 :
    ¬ ∀ (N A S : ℕ), 0 < N → 0 < A → ∀ (α r : ℚ), α ≤ (A : ℚ) / N → r ≤ (S : ℚ) / A → α * r ≤ (S : ℚ) / N := by
  intro h
  have := h 1 1 0 one_pos one_pos (-1) (-1) (by norm_num) (by norm_num)
  norm_num at this

/-! ### Section 4 -/

/-- `equal_law_same_share` needs one law for both masses: with the useful mass on one observed value and the harmful
mass on the other, the gate that passes the first serves all the useful mass and passes none of the harmful. -/
theorem unequal_laws_separate :
    ¬ ∀ (wU wH g : Fin 2 → ℚ), (∑ o, g o * wH o) * (∑ o, wU o) = (∑ o, g o * wU o) * (∑ o, wH o) := by
  intro h
  have := h ![1, 0] ![0, 1] ![1, 0]
  simp [Fin.sum_univ_two] at this

end Veil.ThreatsControls
