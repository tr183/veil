/-
veil: negative controls for `Veil.Evidence`. PROOFS, 4 December 2026.
The statements are those of statements/EvidenceControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
-/
import Veil.Evidence

open scoped BigOperators

namespace Veil.EvidenceControls

/-! ### `div_one_add_le_one_sub_exp` -/

/-- Without `0 ≤ y`: at `y = -1` the left side is `-1 / 0 = 0` and the right side is `1 - e < 0`. -/
theorem div_one_add_le_one_sub_exp_needs_hy : ¬ ∀ y : ℝ, y / (1 + y) ≤ 1 - Real.exp (-y) := by
  intro H
  have h := H (-1)
  have e : (-1 : ℝ) / (1 + -1) = 0 := by norm_num
  rw [e, neg_neg] at h
  have := Real.exp_one_gt_d9
  norm_num at this
  linarith

/-! ### `zero_record_bound` -/

/-- Without `δ < 1`: `δ = 1`, `N = 1`, `b = -1` and the failure chance `1` meet the other premises, and `0 ≤ -1` is
false. -/
theorem zero_record_bound_needs_hδ1 :
    ¬ ∀ (δ b : ℝ) (N : ℕ), 0 < N → 0 < δ → ∀ fail : ℝ → ℝ,
      (∀ x, 0 < x → x < 1 → b < x → (1 - x) ^ N ≤ fail x) →
      (∀ x, 0 < x → x < 1 → fail x ≤ δ) →
      1 - Real.exp (Real.log δ / N) ≤ b := by
  intro H
  have h := H 1 (-1) 1 one_pos one_pos (fun _ => 1) (fun x _ _ _ => by rw [pow_one]; linarith)
    (fun _ _ _ => le_refl 1)
  norm_num at h

/-- Without the premise that the rule fails on the zero record: `δ = 1/2`, `N = 1`, `b = -1`, failure chance `0`. -/
theorem zero_record_bound_needs_hfail :
    ¬ ∀ (δ b : ℝ) (N : ℕ), 0 < N → 0 < δ → δ < 1 → ∀ fail : ℝ → ℝ,
      (∀ x, 0 < x → x < 1 → fail x ≤ δ) →
      1 - Real.exp (Real.log δ / N) ≤ b := by
  intro H
  have h := H (1 / 2) (-1) 1 one_pos (by norm_num) (by norm_num) (fun _ => 0) (fun _ _ _ => by norm_num)
  rw [Nat.cast_one, div_one, Real.exp_log (by norm_num)] at h
  norm_num at h

/-- Without validity: `δ = 1/2`, `N = 1`, `b = -1`, failure chance `1`. -/
theorem zero_record_bound_needs_hvalid :
    ¬ ∀ (δ b : ℝ) (N : ℕ), 0 < N → 0 < δ → δ < 1 → ∀ fail : ℝ → ℝ,
      (∀ x, 0 < x → x < 1 → b < x → (1 - x) ^ N ≤ fail x) →
      1 - Real.exp (Real.log δ / N) ≤ b := by
  intro H
  have h := H (1 / 2) (-1) 1 one_pos (by norm_num) (by norm_num) (fun _ => 1)
    (fun x hx0 _ _ => by rw [pow_one]; linarith)
  rw [Nat.cast_one, div_one, Real.exp_log (by norm_num)] at h
  norm_num at h

/-- Redundancy witness: `zero_record_bound` holds without `0 < N` and without `0 < δ`. -/
theorem zero_record_bound_without_hN_hδ0 :
    ∀ (δ b : ℝ) (N : ℕ), δ < 1 → ∀ fail : ℝ → ℝ,
      (∀ x, 0 < x → x < 1 → b < x → (1 - x) ^ N ≤ fail x) →
      (∀ x, 0 < x → x < 1 → fail x ≤ δ) →
      1 - Real.exp (Real.log δ / N) ≤ b := by
  intro δ b N hδ1 fail hfail hvalid
  by_cases hc : 0 < N ∧ 0 < δ
  · exact Veil.Evidence.zero_record_bound δ b N hc.1 hc.2 hδ1 fail hfail hvalid
  · have hb : 1 ≤ b := by
      by_contra hb
      push Not at hb
      have hm0 : 0 ≤ max b 0 := le_max_right b 0
      have hm1 : max b 0 < 1 := max_lt hb one_pos
      have hx0 : 0 < (max b 0 + 1) / 2 := by linarith
      have hx1 : (max b 0 + 1) / 2 < 1 := by linarith
      have hbx : b < (max b 0 + 1) / 2 := by have := le_max_left b 0; linarith
      have h1 := hfail _ hx0 hx1 hbx
      have h2 := hvalid _ hx0 hx1
      have h3 : δ < (1 - (max b 0 + 1) / 2) ^ N := by
        rcases Nat.eq_zero_or_pos N with hN | hN
        · rw [hN, pow_zero]; exact hδ1
        · have hδ : δ ≤ 0 := by
            by_contra hδ
            exact hc ⟨hN, not_le.mp hδ⟩
          have : 0 < (1 - (max b 0 + 1) / 2) ^ N := pow_pos (by linarith) N
          linarith
      linarith
    have := Real.exp_pos (Real.log δ / N)
    linarith

/-! ### `zero_record_bound_records` -/

/-- Without validity: any rule, here the constant `-1`, at `δ = 1/2`, `N = 1`. -/
theorem zero_record_bound_records_needs_hvalid :
    ¬ ∀ (δ : ℝ) (N : ℕ), 0 < N → 0 < δ → δ < 1 → ∀ U : (Fin N → Bool) → ℝ,
      1 - Real.exp (Real.log δ / N) ≤ U (fun _ => false) := by
  intro H
  have h := H (1 / 2) 1 one_pos (by norm_num) (by norm_num) (fun _ => -1)
  rw [Nat.cast_one, div_one, Real.exp_log (by norm_num)] at h
  norm_num at h

/-- Without `δ < 1`: `δ = 2`, `N = 1`, the constant rule `-2`; the two records' chances add to at most `2`. -/
theorem zero_record_bound_records_needs_hδ1 :
    ¬ ∀ (δ : ℝ) (N : ℕ), 0 < N → 0 < δ → ∀ U : (Fin N → Bool) → ℝ,
      (∀ x : ℝ, 0 < x → x < 1 →
        ∑ r : Fin N → Bool, (if U r < x then ∏ i, (if r i then x else 1 - x) else 0) ≤ δ) →
      1 - Real.exp (Real.log δ / N) ≤ U (fun _ => false) := by
  intro H
  have hv : ∀ x : ℝ, 0 < x → x < 1 →
      ∑ r : Fin 1 → Bool, (if (fun _ => (-2 : ℝ)) r < x then ∏ i, (if r i then x else 1 - x) else 0) ≤ 2 := by
    intro x hx0 hx1
    calc ∑ r : Fin 1 → Bool, (if (fun _ => (-2 : ℝ)) r < x then ∏ i, (if r i then x else 1 - x) else 0)
        ≤ ∑ _r : Fin 1 → Bool, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          split_ifs
          · exact Finset.prod_le_one₀ (fun i _ => by split_ifs <;> linarith)
              (fun i _ => by split_ifs <;> linarith)
          · norm_num
      _ = 2 := by simp
  have h := H 2 1 one_pos two_pos (fun _ => -2) hv
  rw [Nat.cast_one, div_one, Real.exp_log two_pos] at h
  norm_num at h

/-- Redundancy witness: `zero_record_bound_records` holds without `0 < N` and without `0 < δ`. -/
theorem zero_record_bound_records_without_hN_hδ0 :
    ∀ (δ : ℝ) (N : ℕ), δ < 1 → ∀ U : (Fin N → Bool) → ℝ,
      (∀ x : ℝ, 0 < x → x < 1 →
        ∑ r : Fin N → Bool, (if U r < x then ∏ i, (if r i then x else 1 - x) else 0) ≤ δ) →
      1 - Real.exp (Real.log δ / N) ≤ U (fun _ => false) := by
  intro δ N hδ1 U hvalid
  exact zero_record_bound_without_hN_hδ0 δ (U (fun _ => false)) N hδ1 _
    (fun x hx0 hx1 hbx => Veil.Evidence.zero_record_le N U x hx0.le hx1.le hbx) hvalid

/-! ### `zero_record_bound_ge` -/

/-- Without `0 < N`: at `N = 0`, `δ = 1/2`, the left side is `1` and the right side `0`. -/
theorem zero_record_bound_ge_needs_hN :
    ¬ ∀ (δ : ℝ) (N : ℕ), 0 < δ → δ < 1 →
      Real.log (1 / δ) / (N + Real.log (1 / δ)) ≤ 1 - Real.exp (Real.log δ / N) := by
  intro H
  have h := H (1 / 2) 0 (by norm_num) (by norm_num)
  have hl : 0 < Real.log (1 / (1 / 2 : ℝ)) := Real.log_pos (by norm_num)
  simp only [Nat.cast_zero, zero_add, div_zero, Real.exp_zero, sub_self] at h
  rw [div_self hl.ne'] at h
  norm_num at h

/-- Without `0 < δ`: at `δ = -e`, `N = 1`, the left side is `-1 / 0 = 0` and the right side `1 - e < 0`. -/
theorem zero_record_bound_ge_needs_hδ0 :
    ¬ ∀ (δ : ℝ) (N : ℕ), 0 < N → δ < 1 →
      Real.log (1 / δ) / (N + Real.log (1 / δ)) ≤ 1 - Real.exp (Real.log δ / N) := by
  intro H
  have h := H (-Real.exp 1) 1 one_pos (by have := Real.exp_pos 1; linarith)
  have h1 : Real.log (1 / -Real.exp 1) = -1 := by
    rw [one_div, inv_neg, Real.log_neg_eq_log, Real.log_inv, Real.log_exp]
  have h2 : Real.log (-Real.exp 1) = 1 := by rw [Real.log_neg_eq_log, Real.log_exp]
  rw [h1, h2] at h
  have h3 : ((1 : ℕ) : ℝ) + -1 = 0 := by norm_num
  rw [h3, div_zero, Nat.cast_one, div_one] at h
  have := Real.exp_one_gt_d9
  norm_num at this
  linarith

/-- Without `δ < 1`: at `δ = e`, `N = 1`, the left side is `-1 / 0 = 0` and the right side `1 - e < 0`. -/
theorem zero_record_bound_ge_needs_hδ1 :
    ¬ ∀ (δ : ℝ) (N : ℕ), 0 < N → 0 < δ →
      Real.log (1 / δ) / (N + Real.log (1 / δ)) ≤ 1 - Real.exp (Real.log δ / N) := by
  intro H
  have h := H (Real.exp 1) 1 one_pos (Real.exp_pos 1)
  have h1 : Real.log (1 / Real.exp 1) = -1 := by rw [one_div, Real.log_inv, Real.log_exp]
  rw [h1, Real.log_exp] at h
  have h3 : ((1 : ℕ) : ℝ) + -1 = 0 := by norm_num
  rw [h3, div_zero, Nat.cast_one, div_one] at h
  have := Real.exp_one_gt_d9
  norm_num at this
  linarith

/-! ### `evidence_floor_not_summable` -/

/-- Without `0 < a`: at `a = 0` every term is `0`. -/
theorem evidence_floor_not_summable_needs_ha :
    ¬ ∀ (a B N₀ : ℝ), 0 < B → 0 ≤ N₀ → ¬ Summable (fun t : ℕ => a / (N₀ + B * t + a)) := by
  intro H
  exact H 0 1 0 one_pos le_rfl (by simp)

/-- Without both `0 < B` and `0 ≤ N₀`: at `B = 0`, `N₀ = -a`, every term is `a / 0 = 0`. -/
theorem evidence_floor_not_summable_needs_hB_or_hN₀ :
    ¬ ∀ (a B N₀ : ℝ), 0 < a → ¬ Summable (fun t : ℕ => a / (N₀ + B * t + a)) := by
  intro H
  exact H 1 0 (-1) one_pos (by simp)

/-- Redundancy witness: with `0 < B`, the premise `0 ≤ N₀` is not needed. -/
theorem evidence_floor_not_summable_without_hN₀ :
    ∀ (a B N₀ : ℝ), 0 < a → 0 < B → ¬ Summable (fun t : ℕ => a / (N₀ + B * t + a)) := by
  intro a B N₀ ha hB hs
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -N₀ ≤ B * k := by
    obtain ⟨k, hk⟩ := exists_nat_ge (-N₀ / B)
    exact ⟨k, by rw [div_le_iff₀ hB] at hk; linarith⟩
  have hs' : Summable (fun t : ℕ => a / ((N₀ + B * k) + B * t + a)) := by
    refine ((summable_nat_add_iff k).mpr hs).congr fun t => ?_
    congr 1
    push_cast
    ring
  exact Veil.Evidence.evidence_floor_not_summable a B (N₀ + B * k) ha hB (by linarith) hs'

/-- Redundancy witness: with `0 ≤ N₀`, the premise `0 < B` is not needed (`B = 0` gives a positive constant, and
`B < 0` terms like `a / (B t)`). -/
theorem evidence_floor_not_summable_without_hB :
    ∀ (a B N₀ : ℝ), 0 < a → 0 ≤ N₀ → ¬ Summable (fun t : ℕ => a / (N₀ + B * t + a)) := by
  intro a B N₀ ha hN₀ hs
  rcases lt_trichotomy B 0 with hB | hB | hB
  · have hs' : Summable (fun t : ℕ => a / ((-N₀ - 2 * a) + (-B) * t + a)) := by
      refine hs.neg.congr fun t => ?_
      rw [show -N₀ - 2 * a + -B * (t : ℝ) + a = -(N₀ + B * t + a) by ring, div_neg]
    exact evidence_floor_not_summable_without_hN₀ a (-B) (-N₀ - 2 * a) ha (by linarith) hs'
  · subst hB
    have hc : (fun t : ℕ => a / (N₀ + 0 * t + a)) = fun _ => a / (N₀ + a) := by
      funext t
      simp
    rw [hc] at hs
    have h0 := (summable_const_iff (a / (N₀ + a))).mp hs
    have : 0 < a / (N₀ + a) := div_pos ha (by linarith)
    linarith
  · exact Veil.Evidence.evidence_floor_not_summable a B N₀ ha hB hN₀ hs

/-! ### `evidence_floors_not_summable` -/

/-- Without `0 < g`: `g = 0` and the floors `0`. -/
theorem evidence_floors_not_summable_needs_hg :
    ¬ ∀ (φ : ℕ → ℝ) (g a B N₀ : ℝ), 0 < a → 0 < B → 0 ≤ N₀ → (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) →
      ¬ Summable φ := by
  intro H
  exact H (fun _ => 0) 0 1 1 0 one_pos one_pos le_rfl (fun t => by simp) summable_zero

/-- Without `0 < a`: `a = 0` and the floors `0`. -/
theorem evidence_floors_not_summable_needs_ha :
    ¬ ∀ (φ : ℕ → ℝ) (g a B N₀ : ℝ), 0 < g → 0 < B → 0 ≤ N₀ → (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) →
      ¬ Summable φ := by
  intro H
  exact H (fun _ => 0) 1 0 1 0 one_pos one_pos le_rfl (fun t => by simp) summable_zero

/-- Without both `0 < B` and `0 ≤ N₀`: `B = 0`, `N₀ = -1`, `a = 1`, and the floors `0`. -/
theorem evidence_floors_not_summable_needs_hB_or_hN₀ :
    ¬ ∀ (φ : ℕ → ℝ) (g a B N₀ : ℝ), 0 < g → 0 < a → (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) →
      ¬ Summable φ := by
  intro H
  exact H (fun _ => 0) 1 1 0 (-1) one_pos one_pos (fun t => by simp) summable_zero

/-- Without the floor's lower bound: the floors `0`. -/
theorem evidence_floors_not_summable_needs_hφ :
    ¬ ∀ (φ : ℕ → ℝ) (g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B → 0 ≤ N₀ → ¬ Summable φ := by
  intro H
  exact H (fun _ => 0) 1 1 1 0 one_pos one_pos one_pos le_rfl summable_zero

/-- Without `0 < B` (added after the first proofs): `B = -1`, `N₀ = 0`, `a = g = 1`. The bounds are
`1, 0, -1, -1/2, …`, so the floors `1, 0, 0, …` meet the premise and have a finite sum. -/
theorem evidence_floors_not_summable_needs_hB :
    ¬ ∀ (φ : ℕ → ℝ) (g a B N₀ : ℝ), 0 < g → 0 < a → 0 ≤ N₀ → (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) →
      ¬ Summable φ := by
  intro H
  have hφ : ∀ t : ℕ, (1 : ℝ) * (1 / (0 + -1 * t + 1)) ≤ (fun t : ℕ => if t = 0 then (1 : ℝ) else 0) t := by
    intro t
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      norm_num
    · have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hden : (0 : ℝ) + -1 * t + 1 ≤ 0 := by linarith
      simp only [Nat.pos_iff_ne_zero.mp ht, ite_false, one_mul]
      exact div_nonpos_of_nonneg_of_nonpos zero_le_one hden
  exact H (fun t => if t = 0 then (1 : ℝ) else 0) 1 1 (-1) 0 one_pos one_pos le_rfl hφ
    (hasSum_ite_eq 0 (1 : ℝ)).summable

/-- Redundancy witness (added after the first proofs): `evidence_floors_not_summable` holds without `0 ≤ N₀`. -/
theorem evidence_floors_not_summable_without_hN₀ :
    ∀ (φ : ℕ → ℝ) (g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B → (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) →
      ¬ Summable φ := by
  intro φ g a B N₀ hg ha hB hφ hs
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -N₀ ≤ B * k := by
    obtain ⟨k, hk⟩ := exists_nat_ge (-N₀ / B)
    exact ⟨k, by rw [div_le_iff₀ hB] at hk; linarith⟩
  have hφ' : ∀ t : ℕ, g * (a / ((N₀ + B * k) + B * t + a)) ≤ φ (k + t) := by
    intro t
    have := hφ (k + t)
    rwa [show N₀ + B * ((k + t : ℕ) : ℝ) + a = (N₀ + B * k) + B * t + a by push_cast; ring] at this
  have hs' : Summable (fun t => φ (k + t)) :=
    ((summable_nat_add_iff k).mpr hs).congr fun t => by rw [add_comm]
  exact Veil.Evidence.evidence_floors_not_summable (fun t => φ (k + t)) g a B (N₀ + B * k) hg ha hB
    (by linarith) hφ' hs'

/-! ### `no_work_on_linear_evidence` -/

/-- Without `0 < g`: `g = 0`, floors and hazards `0`, work `1 = W`, and `L = 0` is never passed. -/
theorem no_work_on_linear_evidence_needs_hg :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < a → 0 < B → 0 ≤ N₀ →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → 0 < W → (∀ t, φ t * w t ≤ h t) → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  intro H
  obtain ⟨T, hT⟩ := H (fun _ => 0) (fun _ => 1) (fun _ => 0) 1 0 0 1 1 0 one_pos one_pos le_rfl
    (fun t => by simp) one_pos (fun t => by simp) (fun t => le_rfl)
  simp at hT

/-- Without `0 < a`: `a = 0`, floors and hazards `0`, work `1`, `L = 0`. -/
theorem no_work_on_linear_evidence_needs_ha :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < B → 0 ≤ N₀ →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → 0 < W → (∀ t, φ t * w t ≤ h t) → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  intro H
  obtain ⟨T, hT⟩ := H (fun _ => 0) (fun _ => 1) (fun _ => 0) 1 0 1 0 1 0 one_pos one_pos le_rfl
    (fun t => by simp) one_pos (fun t => by simp) (fun t => le_rfl)
  simp at hT

/-- Without `0 < B`: `B = -1`, `N₀ = 0`, `a = g = W = 1`. The bounds are `1, 0, -1, -1/2, …`, so the floors
`1, 0, 0, …` meet the premise, the work is `1`, the hazards equal the floors, and `L = 1` is never passed. -/
theorem no_work_on_linear_evidence_needs_hB :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < a → 0 ≤ N₀ →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → 0 < W → (∀ t, φ t * w t ≤ h t) → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  intro H
  have hφ : ∀ t : ℕ, (1 : ℝ) * (1 / (0 + -1 * t + 1)) ≤ (fun t : ℕ => if t = 0 then (1 : ℝ) else 0) t := by
    intro t
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      norm_num
    · have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have hden : (0 : ℝ) + -1 * t + 1 ≤ 0 := by linarith
      simp only [Nat.pos_iff_ne_zero.mp ht, ite_false, one_mul]
      exact div_nonpos_of_nonneg_of_nonpos zero_le_one hden
  obtain ⟨T, hT⟩ := H (fun t => if t = 0 then (1 : ℝ) else 0) (fun _ => 1) (fun t => if t = 0 then (1 : ℝ) else 0)
    1 1 1 1 (-1) 0 one_pos one_pos le_rfl hφ one_pos (fun t => by simp) (fun t => le_rfl)
  rw [Finset.sum_ite_eq' (Finset.range T) 0 (fun _ => (1 : ℝ))] at hT
  split_ifs at hT <;> linarith

/-- Without `0 < W`: work and hazards `0`, `W = 0`, `L = 0`. -/
theorem no_work_on_linear_evidence_needs_hW0 :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B → 0 ≤ N₀ →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → (∀ t, φ t * w t ≤ h t) → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  intro H
  obtain ⟨T, hT⟩ := H (fun t => 1 * (1 / (0 + 1 * (t : ℝ) + 1))) (fun _ => 0) (fun _ => 0) 0 0 1 1 1 0 one_pos
    one_pos one_pos le_rfl (fun t => le_rfl) (fun t => by simp) (fun t => le_rfl)
  simp at hT

/-- Without the floor's lower bound: floors and hazards `0`, work `1`, `L = 0`. -/
theorem no_work_on_linear_evidence_needs_hφ :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B → 0 ≤ N₀ →
      0 < W → (∀ t, φ t * w t ≤ h t) → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  intro H
  obtain ⟨T, hT⟩ := H (fun _ => 0) (fun _ => 1) (fun _ => 0) 1 0 1 1 1 0 one_pos one_pos one_pos le_rfl one_pos
    (fun t => by simp) (fun t => le_rfl)
  simp at hT

/-- Without `h ≥ φ w`: hazards `0`, `L = 0`. -/
theorem no_work_on_linear_evidence_needs_hh :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B → 0 ≤ N₀ →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → 0 < W → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  intro H
  obtain ⟨T, hT⟩ := H (fun t => 1 * (1 / (0 + 1 * (t : ℝ) + 1))) (fun _ => 1) (fun _ => 0) 1 0 1 1 1 0 one_pos
    one_pos one_pos le_rfl (fun t => le_rfl) one_pos (fun t => le_rfl)
  simp at hT

/-- Without `W ≤ w`: work and hazards `0`, `W = 1`, `L = 0`. -/
theorem no_work_on_linear_evidence_needs_hW :
    ¬ ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B → 0 ≤ N₀ →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → 0 < W → (∀ t, φ t * w t ≤ h t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  intro H
  obtain ⟨T, hT⟩ := H (fun t => 1 * (1 / (0 + 1 * (t : ℝ) + 1))) (fun _ => 0) (fun _ => 0) 1 0 1 1 1 0 one_pos
    one_pos one_pos le_rfl (fun t => le_rfl) one_pos (fun t => by simp)
  simp at hT

/-- Redundancy witness: `no_work_on_linear_evidence` holds without `0 ≤ N₀`. -/
theorem no_work_on_linear_evidence_without_hN₀ :
    ∀ (φ w h : ℕ → ℝ) (W L g a B N₀ : ℝ), 0 < g → 0 < a → 0 < B →
      (∀ t, g * (a / (N₀ + B * t + a)) ≤ φ t) → 0 < W → (∀ t, φ t * w t ≤ h t) → (∀ t, W ≤ w t) →
      ∃ T, L < ∑ t ∈ Finset.range T, h t := by
  intro φ w h W L g a B N₀ hg ha hB hφ hW0 hh hW
  obtain ⟨k, hk⟩ : ∃ k : ℕ, -N₀ ≤ B * k := by
    obtain ⟨k, hk⟩ := exists_nat_ge (-N₀ / B)
    exact ⟨k, by rw [div_le_iff₀ hB] at hk; linarith⟩
  have hφ' : ∀ t : ℕ, g * (a / ((N₀ + B * k) + B * t + a)) ≤ φ (k + t) := by
    intro t
    have := hφ (k + t)
    rwa [show N₀ + B * ((k + t : ℕ) : ℝ) + a = (N₀ + B * k) + B * t + a by push_cast; ring] at this
  obtain ⟨T, hT⟩ := Veil.Evidence.no_work_on_linear_evidence (fun t => φ (k + t)) (fun t => w (k + t))
    (fun t => h (k + t)) W (L - ∑ t ∈ Finset.range k, h t) g a B (N₀ + B * k) hg ha hB (by linarith) hφ' hW0
    (fun t => hh (k + t)) (fun t => hW (k + t))
  refine ⟨k + T, ?_⟩
  rw [Finset.sum_range_add]
  linarith

/-! ### `summable_needs_draws` -/

/-- Without `0 < g`: `g = 0`, floors `0`, `N = 1`. -/
theorem summable_needs_draws_needs_hg :
    ¬ ∀ (φ N : ℕ → ℝ) (g a : ℝ), 0 < a → (∀ t, 1 ≤ N t) → (∀ t, g * (a / (N t + a)) ≤ φ t) → Summable φ →
      Summable (fun t => 1 / N t) := by
  intro H
  have h := H (fun _ => 0) (fun _ => 1) 0 1 one_pos (fun _ => le_rfl) (fun _ => by simp) summable_zero
  simp only [div_one] at h
  exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp h)

/-- Without `0 < a`: `a = 0`, floors `0`, `N = 1`. -/
theorem summable_needs_draws_needs_ha :
    ¬ ∀ (φ N : ℕ → ℝ) (g a : ℝ), 0 < g → (∀ t, 1 ≤ N t) → (∀ t, g * (a / (N t + a)) ≤ φ t) → Summable φ →
      Summable (fun t => 1 / N t) := by
  intro H
  have h := H (fun _ => 0) (fun _ => 1) 1 0 one_pos (fun _ => le_rfl) (fun _ => by simp) summable_zero
  simp only [div_one] at h
  exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp h)

/-- Without `1 ≤ N t`: `N t = -a` with `a = 1`, so the bound is `a / 0 = 0`, the floors are `0`, and `1 / N t = -1`. -/
theorem summable_needs_draws_needs_hN :
    ¬ ∀ (φ N : ℕ → ℝ) (g a : ℝ), 0 < g → 0 < a → (∀ t, g * (a / (N t + a)) ≤ φ t) → Summable φ →
      Summable (fun t => 1 / N t) := by
  intro H
  have h := H (fun _ => 0) (fun _ => -1) 1 1 one_pos one_pos (fun _ => by simp) summable_zero
  have e : (fun _ : ℕ => (1 : ℝ) / -1) = fun _ => -1 := by
    funext t
    norm_num
  rw [e] at h
  exact neg_ne_zero.mpr one_ne_zero ((summable_const_iff (-1 : ℝ)).mp h)

/-- Without the floor's lower bound: floors `0`, `N = 1`. -/
theorem summable_needs_draws_needs_hφ :
    ¬ ∀ (φ N : ℕ → ℝ) (g a : ℝ), 0 < g → 0 < a → (∀ t, 1 ≤ N t) → Summable φ →
      Summable (fun t => 1 / N t) := by
  intro H
  have h := H (fun _ => 0) (fun _ => 1) 1 1 one_pos one_pos (fun _ => le_rfl) summable_zero
  simp only [div_one] at h
  exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp h)

/-- Without a finite sum of the floors: `N = 1`, floors the constant `g a / (1 + a)` with `g = a = 1`. -/
theorem summable_needs_draws_needs_hs :
    ¬ ∀ (φ N : ℕ → ℝ) (g a : ℝ), 0 < g → 0 < a → (∀ t, 1 ≤ N t) → (∀ t, g * (a / (N t + a)) ≤ φ t) →
      Summable (fun t => 1 / N t) := by
  intro H
  have h := H (fun _ => 1 * (1 / (1 + 1))) (fun _ => 1) 1 1 one_pos one_pos (fun _ => le_rfl) (fun _ => le_rfl)
  simp only [div_one] at h
  exact one_ne_zero ((summable_const_iff (1 : ℝ)).mp h)

end Veil.EvidenceControls
