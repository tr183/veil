/-
veil: negative controls for `Veil.Install`. PROOFS, 4 December 2026.
The statements are those of statements/InstallControls_Statements.lean, word for word. Helper lemmas carry docstrings
beginning `(helper)`. The statements were read blind, against their intended text and the paper and before any proof
existed, by the reader who then wrote these proofs; they were checked here: the word-for-word check, a build, the axiom
audit and a replay.
Each control is a true statement, the negation of a nearby claim: a premise of a statement of the module dropped (every
other premise kept), or its conclusion strengthened or changed to a form a reader might expect. Its docstring names the
instance. Controls show which premises carry weight.
The last section adds two statements the read proposed, `veto_beats_all_k_iff` and `no_split_attained`, which the
paper's wording of Proposition 10.10 (b) and (c) relies on.
-/
import Veil.Install

open scoped BigOperators
open Filter Topology

namespace Veil.InstallControls

open Veil.Install

/-! ## Top and bottom sums -/

/-- (helper) With one party, the top sum of one entry is that entry. -/
theorem topSum_fin1 (v : Fin 1 → ℝ) : topSum 1 v = v 0 := by
  obtain ⟨A, hA, hAe⟩ := blind_exists_topSum_eq 1 v (by simp)
  have hA' : A = Finset.univ := Finset.eq_univ_of_card A (by simp [hA])
  rw [← hAe, hA', Fin.sum_univ_one]

/-- (helper) With two parties, the top sum of one entry is the larger entry. -/
theorem topSum_fin2 (v : Fin 2 → ℝ) : topSum 1 v = max (v 0) (v 1) := by
  apply le_antisymm
  · obtain ⟨A, hA, hAe⟩ := blind_exists_topSum_eq 1 v (by simp)
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA
    rw [← hAe, Finset.sum_singleton]
    fin_cases a <;> simp
  · apply max_le
    · simpa using blind_le_topSum 1 v {0} (by simp)
    · simpa using blind_le_topSum 1 v {1} (by simp)

/-- (helper) With two parties, the bottom sum of one entry is the smaller entry. -/
theorem botSum_fin2 (v : Fin 2 → ℝ) : botSum 1 v = min (v 0) (v 1) := by
  have h := topSum_neg 1 v
  simp only [topSum_fin2] at h
  rcases le_total (v 0) (v 1) with h01 | h01
  · rw [min_eq_left h01]
    rw [max_eq_left (by linarith)] at h
    linarith
  · rw [min_eq_right h01]
    rw [max_eq_right (by linarith)] at h
    linarith

/-- (helper) With one party, no set of two exists: the top sum of two is `0`. -/
theorem topSum_two_fin1 (e : Fin 1 → ℝ) : topSum 2 e = 0 :=
  blind_topSum_of_lt e (by simp)

/-- (helper) With one party, the bottom sum of two is `0`. -/
theorem botSum_two_fin1 (e : Fin 1 → ℝ) : botSum 2 e = 0 := by
  have h := topSum_neg 2 e
  rw [topSum_two_fin1] at h
  linarith

/-- (helper) With no party, the bottom sum of one is `0`. -/
theorem botSum_one_fin0 (e : Fin 0 → ℝ) : botSum 1 e = 0 := by
  have h := topSum_neg 1 e
  rw [blind_topSum_of_lt (m := 1) (fun p => -e p) (by simp)] at h
  linarith

/-- **Control for `topSum_add_const`: `hm` is needed.** One party, `m = 2`, `c = 1`, `v = 0`: no set of two parties
exists, so both top sums are `0`, but `m · c = 2`. -/
theorem topSum_add_const_needs_hm :
    ¬ ∀ (m : ℕ) (c : ℝ) (v : Fin 1 → ℝ), topSum m (fun p => c + v p) = m * c + topSum m v := by
  intro H
  have h1 := H 2 1 (fun _ => 0)
  rw [topSum_two_fin1, topSum_two_fin1] at h1
  norm_num at h1

/-- **Control for `card_mul_topSum_ge`: `hm` is needed.** One party, `m = 2`, `v = 1`: `2 · 1 > 1 · 0`. -/
theorem card_mul_topSum_ge_needs_hm :
    ¬ ∀ (m : ℕ) (v : Fin 1 → ℝ), (m : ℝ) * ∑ p, v p ≤ (Fintype.card (Fin 1) : ℝ) * topSum m v := by
  intro H
  have h1 := H 2 (fun _ => 1)
  rw [topSum_two_fin1] at h1
  norm_num at h1

/-- **Control for `card_mul_botSum_le`: `hm` is needed.** One party, `m = 2`, `v = −1`: `1 · 0 > 2 · (−1)`. -/
theorem card_mul_botSum_le_needs_hm :
    ¬ ∀ (m : ℕ) (v : Fin 1 → ℝ), (Fintype.card (Fin 1) : ℝ) * botSum m v ≤ (m : ℝ) * ∑ p, v p := by
  intro H
  have h1 := H 2 (fun _ => -1)
  rw [botSum_two_fin1] at h1
  norm_num at h1

/-- **Control for `botSum_eq_sup_theta`: `hm` is needed.** No party, `m = 1`, `θ = 1`: `m θ − 0 = 1 > 0`. -/
theorem botSum_eq_sup_theta_needs_hm :
    ¬ ∀ (m : ℕ) (x : Fin 0 → ℝ), (∀ θ : ℝ, (m : ℝ) * θ - ∑ p, max (θ - x p) 0 ≤ botSum m x) ∧
      ∃ θ : ℝ, (m : ℝ) * θ - ∑ p, max (θ - x p) 0 = botSum m x := by
  intro H
  have h1 := (H 1 (fun _ => 0)).1 1
  rw [botSum_one_fin0] at h1
  norm_num at h1

/-! ## Proposition 10.9 -/

/-- **Control for `riskHazard_unit_tight`: `hle` is needed.** Two parties, `m = 1`, `g = 1`, `ib = 0`, `λ_A = 1`,
`λ_H = 0`, `u = uo = 0`, `e = (0, 1)`: the hazard is `1`, the formula gives `0`. -/
theorem riskHazard_unit_tight_needs_hle :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo e : Fin 2 → ℝ), m ≤ Fintype.card (Fin 2) → 0 ≤ g →
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
        m * g * lamA + lamH * ∑ p, uo p + (g * (ib - lamA) * topSum m e + ∑ p, (u p - lamH * uo p) * e p) := by
  intro H
  have h1 := H 1 1 0 1 0 (fun _ => 0) (fun _ => 0) ![0, 1] (by simp) (by norm_num)
  norm_num [riskHazard2, topSum_fin2, Fin.sum_univ_two, max_def] at h1

/-- **Control for `riskHazard_unit_tight`: `hg` is needed.** Two parties, `m = 1`, `g = −1`, `ib = 1`, `λ_A = 0`,
`λ_H = 0`, `u = uo = 0`, `e = (0, 1)`: the hazard is `0`, the formula gives `−1`. -/
theorem riskHazard_unit_tight_needs_hg :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo e : Fin 2 → ℝ), m ≤ Fintype.card (Fin 2) → lamA ≤ ib →
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
        m * g * lamA + lamH * ∑ p, uo p + (g * (ib - lamA) * topSum m e + ∑ p, (u p - lamH * uo p) * e p) := by
  intro H
  have h1 := H 1 (-1) 1 0 0 (fun _ => 0) (fun _ => 0) ![0, 1] (by simp) (by norm_num)
  norm_num [riskHazard2, topSum_fin2, Fin.sum_univ_two, max_def] at h1

/-- **Control for `riskHazard_unit_tight`: `hm` is needed.** One party, `m = 2`, `g = ib = λ_A = 1`, the rest `0`:
the hazard is `0`, the formula gives `2`. -/
theorem riskHazard_unit_tight_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo e : Fin 1 → ℝ), 0 ≤ g → lamA ≤ ib →
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
        m * g * lamA + lamH * ∑ p, uo p + (g * (ib - lamA) * topSum m e + ∑ p, (u p - lamH * uo p) * e p) := by
  intro H
  have h1 := H 2 1 1 1 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (by norm_num) (by norm_num)
  norm_num [riskHazard2, topSum_two_fin1, Fin.sum_univ_one] at h1

/-- **Control for `riskHazard_unit_leaky`: `hlt` is needed.** Two parties, `m = 1`, `g = 1`, `ib = 1`, `λ_A = 0`,
`λ_H = 0`, `u = uo = 0`, `e = (0, 1)`: the hazard is `1`, the formula gives `0`. -/
theorem riskHazard_unit_leaky_needs_hlt :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo e : Fin 2 → ℝ), m ≤ Fintype.card (Fin 2) → 0 ≤ g →
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
        m * g * lamA + lamH * ∑ p, uo p - g * (lamA - ib) * botSum m e + ∑ p, (u p - lamH * uo p) * e p := by
  intro H
  have h1 := H 1 1 1 0 0 (fun _ => 0) (fun _ => 0) ![0, 1] (by simp) (by norm_num)
  norm_num [riskHazard2, topSum_fin2, botSum_fin2, Fin.sum_univ_two, max_def, min_def] at h1

/-- **Control for `riskHazard_unit_leaky`: `hg` is needed.** Two parties, `m = 1`, `g = −1`, `ib = 0`, `λ_A = 1`,
`λ_H = 0`, `u = uo = 0`, `e = (0, 1)`: the hazard is `0`, the formula gives `−1`. -/
theorem riskHazard_unit_leaky_needs_hg :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo e : Fin 2 → ℝ), m ≤ Fintype.card (Fin 2) → ib < lamA →
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
        m * g * lamA + lamH * ∑ p, uo p - g * (lamA - ib) * botSum m e + ∑ p, (u p - lamH * uo p) * e p := by
  intro H
  have h1 := H 1 (-1) 0 1 0 (fun _ => 0) (fun _ => 0) ![0, 1] (by simp) (by norm_num)
  norm_num [riskHazard2, topSum_fin2, botSum_fin2, Fin.sum_univ_two, max_def, min_def] at h1

/-- **Control for `riskHazard_unit_leaky`: `hm` is needed.** One party, `m = 2`, `g = 1`, `ib = 0`, `λ_A = 1`, the
rest `0`: the hazard is `0`, the formula gives `2`. -/
theorem riskHazard_unit_leaky_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo e : Fin 1 → ℝ), 0 ≤ g → ib < lamA →
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e =
        m * g * lamA + lamH * ∑ p, uo p - g * (lamA - ib) * botSum m e + ∑ p, (u p - lamH * uo p) * e p := by
  intro H
  have h1 := H 2 1 0 1 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (by norm_num) (by norm_num)
  norm_num [riskHazard2, topSum_two_fin1, botSum_two_fin1, Fin.sum_univ_one] at h1

open Classical in
/-- **Control for `least_unit_leaky`: `hg` is needed.** One party, `m = 1`, `g = −1`, `ib = 0`, `lam = 1`,
`u = uo = 0`: the formula gives `−1`, but the named plan (serve all) has hazard `0`. -/
theorem least_unit_leaky_needs_hg :
    ¬ ∀ (m : ℕ) (g ib lam : ℝ) (u uo : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → ib < lam → (
      let a : Fin 1 → ℝ := fun p => u p - lam * uo p
      let gg : ℝ := g * (lam - ib)
      let bad : Finset (Fin 1) := Finset.univ.filter (fun p => gg ≤ a p)
      let mid : Finset (Fin 1) := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
      let neg : Finset (Fin 1) := Finset.univ.filter (fun p => a p ≤ 0)
      let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
      let val : ℝ := m * g * lam + lam * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
      (∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
          val ≤ riskHazard m g ib (fun _ => lam) u uo (fun _ => 1) e) ∧
      riskHazard m g ib (fun _ => lam) u uo (fun _ => 1)
          (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val) := by
  intro H
  obtain ⟨-, h1⟩ := H 1 (-1) 0 1 (fun _ => 0) (fun _ => 0) (by simp) (by norm_num)
  norm_num [riskHazard, topSum_fin1, Fin.sum_univ_one, max_def] at h1

open Classical in
/-- **Control for `least_unit_leaky`: `hlt` is needed.** One party, `m = 1`, `g = 1`, `ib = 1`, `lam = 0`,
`u = uo = 0`: the formula gives `0`, but the named plan has hazard `1`. -/
theorem least_unit_leaky_needs_hlt :
    ¬ ∀ (m : ℕ) (g ib lam : ℝ) (u uo : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 ≤ g → (
      let a : Fin 1 → ℝ := fun p => u p - lam * uo p
      let gg : ℝ := g * (lam - ib)
      let bad : Finset (Fin 1) := Finset.univ.filter (fun p => gg ≤ a p)
      let mid : Finset (Fin 1) := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
      let neg : Finset (Fin 1) := Finset.univ.filter (fun p => a p ≤ 0)
      let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
      let val : ℝ := m * g * lam + lam * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
      (∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
          val ≤ riskHazard m g ib (fun _ => lam) u uo (fun _ => 1) e) ∧
      riskHazard m g ib (fun _ => lam) u uo (fun _ => 1)
          (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val) := by
  intro H
  obtain ⟨-, h1⟩ := H 1 1 1 0 (fun _ => 0) (fun _ => 0) (by simp) (by norm_num)
  norm_num [riskHazard, topSum_fin1, Fin.sum_univ_one, max_def] at h1

open Classical in
/-- **Control for `least_unit_leaky`: `hm` is needed.** One party, `m = 2`, `g = 1`, `ib = 1/2`, `lam = 1`,
`u = uo = 0`: the formula gives `1`, but every plan has hazard `0`. -/
theorem least_unit_leaky_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lam : ℝ) (u uo : Fin 1 → ℝ), 0 ≤ g → ib < lam → (
      let a : Fin 1 → ℝ := fun p => u p - lam * uo p
      let gg : ℝ := g * (lam - ib)
      let bad : Finset (Fin 1) := Finset.univ.filter (fun p => gg ≤ a p)
      let mid : Finset (Fin 1) := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
      let neg : Finset (Fin 1) := Finset.univ.filter (fun p => a p ≤ 0)
      let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
      let val : ℝ := m * g * lam + lam * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
      (∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
          val ≤ riskHazard m g ib (fun _ => lam) u uo (fun _ => 1) e) ∧
      riskHazard m g ib (fun _ => lam) u uo (fun _ => 1)
          (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val) := by
  intro H
  obtain ⟨-, h1⟩ := H 2 1 (1/2) 1 (fun _ => 0) (fun _ => 0) (by norm_num) (by norm_num)
  norm_num [riskHazard, topSum_two_fin1, Fin.sum_univ_one, max_def] at h1

/-- **Control for `riskHazard_avg`: `hm` is needed.** One party, `m = 2`, `g = λ_A = λ_H = 1`, the rest `0`, `e = 0`:
the bound is `2`, the hazard times `n` is `0`. -/
theorem riskHazard_avg_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lamA lamH u0 uo0 : ℝ), 0 ≤ g → ∀ e : Fin 1 → ℝ,
      ((Fintype.card (Fin 1) : ℝ) - ∑ p, e p) * (m * g * lamA + lamH * ((Fintype.card (Fin 1) : ℝ) * uo0)) +
          (∑ p, e p) * (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) ≤
        (Fintype.card (Fin 1) : ℝ) *
          riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  intro H
  have h1 := H 2 1 0 1 1 0 0 (by norm_num) (fun _ => 0)
  norm_num [riskHazard2, topSum_two_fin1, Fin.sum_univ_one] at h1

/-- **Control for `riskHazard_const`: `hm` is needed.** One party, `m = 2`, `g = ib = x = 1`, the rest `0`: the
hazard is `0`, the formula gives `2`. -/
theorem riskHazard_const_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lamA lamH u0 uo0 x : ℝ),
      riskHazard2 (ι := Fin 1) m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1)
          (fun _ => x) =
        (1 - x) * (m * g * lamA + lamH * ((Fintype.card (Fin 1) : ℝ) * uo0)) +
          x * (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) := by
  intro H
  have h1 := H 2 1 1 0 0 0 0 1
  norm_num [riskHazard2, topSum_two_fin1, Fin.sum_univ_one] at h1

/-- **Control for `least_sym`: `hm` is needed.** One party, `m = 2`, `g = ib = lam = 1`, `u0 = uo0 = 0`, `e = 0`:
`min A R = 2`, the hazard is `0`. -/
theorem least_sym_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lam u0 uo0 : ℝ) (e : Fin 1 → ℝ), 0 < Fintype.card (Fin 1) → 0 ≤ g → (∀ p, 0 ≤ e p) →
      (∀ p, e p ≤ 1) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) (lam * (m * g + (Fintype.card (Fin 1) : ℝ) * uo0)) ≤
        riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  intro H
  have h1 := H 2 1 1 1 0 0 (fun _ => 0) (by simp) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard, topSum_two_fin1, Fin.sum_univ_one, min_def] at h1

/-- **Control for `least_sym`: `he1` is needed.** One party, `m = 1`, `g = 0`, `ib = 0`, `lam = 1`, `u0 = 0`,
`uo0 = 1`, `e = 2`: `min A R = 0`, the hazard is `−1`. -/
theorem least_sym_needs_he1 :
    ¬ ∀ (m : ℕ) (g ib lam u0 uo0 : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 < Fintype.card (Fin 1) →
      0 ≤ g → (∀ p, 0 ≤ e p) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) (lam * (m * g + (Fintype.card (Fin 1) : ℝ) * uo0)) ≤
        riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  intro H
  have h1 := H 1 0 0 1 0 1 (fun _ => 2) (by simp) (by simp) (by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard, topSum_fin1, Fin.sum_univ_one, min_def] at h1

/-- **Control for `least_sym`: `he0` is needed.** One party, `m = 1`, `g = 0`, `ib = 0`, `lam = 0`, `u0 = 1`,
`uo0 = 0`, `e = −1`: `min A R = 0`, the hazard is `−1`. -/
theorem least_sym_needs_he0 :
    ¬ ∀ (m : ℕ) (g ib lam u0 uo0 : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 < Fintype.card (Fin 1) →
      0 ≤ g → (∀ p, e p ≤ 1) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) (lam * (m * g + (Fintype.card (Fin 1) : ℝ) * uo0)) ≤
        riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  intro H
  have h1 := H 1 0 0 0 1 0 (fun _ => -1) (by simp) (by simp) (by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard, topSum_fin1, Fin.sum_univ_one, min_def] at h1

/-- **Control for `least_sym2`: `hm` is needed.** The instance of `least_sym_needs_hm`, with `λ_A = λ_H = 1`. -/
theorem least_sym2_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lamA lamH u0 uo0 : ℝ) (e : Fin 1 → ℝ), 0 < Fintype.card (Fin 1) → 0 ≤ g →
      (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) (m * g * lamA + lamH * ((Fintype.card (Fin 1) : ℝ) * uo0)) ≤
        riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  intro H
  have h1 := H 2 1 1 1 1 0 0 (fun _ => 0) (by simp) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard2, topSum_two_fin1, Fin.sum_univ_one, min_def] at h1

/-- **Control for `least_sym2`: `he1` is needed.** The instance of `least_sym_needs_he1`, with `λ_A = λ_H = 1`. -/
theorem least_sym2_needs_he1 :
    ¬ ∀ (m : ℕ) (g ib lamA lamH u0 uo0 : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) →
      0 < Fintype.card (Fin 1) → 0 ≤ g → (∀ p, 0 ≤ e p) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) (m * g * lamA + lamH * ((Fintype.card (Fin 1) : ℝ) * uo0)) ≤
        riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  intro H
  have h1 := H 1 0 0 1 1 0 1 (fun _ => 2) (by simp) (by simp) (by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard2, topSum_fin1, Fin.sum_univ_one, min_def] at h1

/-- **Control for `least_sym2`: `he0` is needed.** The instance of `least_sym_needs_he0`, with `λ_A = λ_H = 0`. -/
theorem least_sym2_needs_he0 :
    ¬ ∀ (m : ℕ) (g ib lamA lamH u0 uo0 : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) →
      0 < Fintype.card (Fin 1) → 0 ≤ g → (∀ p, e p ≤ 1) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0) (m * g * lamA + lamH * ((Fintype.card (Fin 1) : ℝ) * uo0)) ≤
        riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  intro H
  have h1 := H 1 0 0 0 0 1 0 (fun _ => -1) (by simp) (by simp) (by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard2, topSum_fin1, Fin.sum_univ_one, min_def] at h1

open Classical in
/-- **Control for `least_unit_leaky2`: `hg` is needed.** The instance of `least_unit_leaky_needs_hg`, with
`λ_A = λ_H = 1`. -/
theorem least_unit_leaky2_needs_hg :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → ib < lamA → (
      let a : Fin 1 → ℝ := fun p => u p - lamH * uo p
      let gg : ℝ := g * (lamA - ib)
      let bad : Finset (Fin 1) := Finset.univ.filter (fun p => gg ≤ a p)
      let mid : Finset (Fin 1) := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
      let neg : Finset (Fin 1) := Finset.univ.filter (fun p => a p ≤ 0)
      let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
      let val : ℝ := m * g * lamA + lamH * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
      (∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
          val ≤ riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e) ∧
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1)
          (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val) := by
  intro H
  obtain ⟨-, h1⟩ := H 1 (-1) 0 1 1 (fun _ => 0) (fun _ => 0) (by simp) (by norm_num)
  norm_num [riskHazard2, topSum_fin1, Fin.sum_univ_one, max_def] at h1

open Classical in
/-- **Control for `least_unit_leaky2`: `hlt` is needed.** The instance of `least_unit_leaky_needs_hlt`, with
`λ_A = λ_H = 0`. -/
theorem least_unit_leaky2_needs_hlt :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 ≤ g → (
      let a : Fin 1 → ℝ := fun p => u p - lamH * uo p
      let gg : ℝ := g * (lamA - ib)
      let bad : Finset (Fin 1) := Finset.univ.filter (fun p => gg ≤ a p)
      let mid : Finset (Fin 1) := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
      let neg : Finset (Fin 1) := Finset.univ.filter (fun p => a p ≤ 0)
      let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
      let val : ℝ := m * g * lamA + lamH * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
      (∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
          val ≤ riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e) ∧
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1)
          (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val) := by
  intro H
  obtain ⟨-, h1⟩ := H 1 1 1 0 0 (fun _ => 0) (fun _ => 0) (by simp) (by norm_num)
  norm_num [riskHazard2, topSum_fin1, Fin.sum_univ_one, max_def] at h1

open Classical in
/-- **Control for `least_unit_leaky2`: `hm` is needed.** The instance of `least_unit_leaky_needs_hm`, with
`λ_A = λ_H = 1`. -/
theorem least_unit_leaky2_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lamA lamH : ℝ) (u uo : Fin 1 → ℝ), 0 ≤ g → ib < lamA → (
      let a : Fin 1 → ℝ := fun p => u p - lamH * uo p
      let gg : ℝ := g * (lamA - ib)
      let bad : Finset (Fin 1) := Finset.univ.filter (fun p => gg ≤ a p)
      let mid : Finset (Fin 1) := Finset.univ.filter (fun p => 0 < a p ∧ a p < gg)
      let neg : Finset (Fin 1) := Finset.univ.filter (fun p => a p ≤ 0)
      let S : ℝ := gg * ((m : ℝ) - (bad.card : ℝ)) - ∑ p ∈ mid, a p
      let val : ℝ := m * g * lamA + lamH * ∑ p, uo p + ∑ p ∈ neg, a p - max 0 S
      (∀ e : Fin 1 → ℝ, (∀ p, 0 ≤ e p) → (∀ p, e p ≤ 1) →
          val ≤ riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1) e) ∧
      riskHazard2 m g ib (fun _ => lamA) (fun _ => lamH) u uo (fun _ => 1)
          (fun p => if (0 < S ∧ a p < gg) ∨ a p ≤ 0 then 1 else 0) = val) := by
  intro H
  obtain ⟨-, h1⟩ := H 2 1 (1/2) 1 1 (fun _ => 0) (fun _ => 0) (by norm_num) (by norm_num)
  norm_num [riskHazard2, topSum_two_fin1, Fin.sum_univ_one, max_def] at h1

/-- **Control for `serve_all_least_of_margin`: `hg` is needed.** One party, `m = 1`, `g = −1`, `ib = 0`, `λ_A = 1`,
`λ_H = u = uo = 0`, `D = 1`, `e = 0`: serving all has hazard `0`, refusing has `−1`. -/
theorem serve_all_least_of_margin_needs_hg :
    ¬ ∀ (m : ℕ) (g ib : ℝ) (lamA lamH u uo D e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → (∀ p, e p ≤ D p) →
      (∀ p, g * max (ib - lamA p) 0 ≤ lamH p * uo p - u p) →
      riskHazard2 m g ib lamA lamH u uo D D ≤ riskHazard2 m g ib lamA lamH u uo D e := by
  intro H
  have h1 := H 1 (-1) 0 (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) (by simp)
    (fun _ => by norm_num) (fun _ => by norm_num [max_def])
  norm_num [riskHazard2, topSum_fin1, Fin.sum_univ_one] at h1

/-- **Control for `serve_all_least_of_margin`: `he` is needed.** One party, `m = 1`, `g = ib = 0`,
`λ_A = λ_H = uo = 0`, `u = −1`, `D = 0`, `e = 1`: serving all has hazard `0`, the plan `e` has `−1`. -/
theorem serve_all_least_of_margin_needs_he :
    ¬ ∀ (m : ℕ) (g ib : ℝ) (lamA lamH u uo D e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 ≤ g →
      (∀ p, g * max (ib - lamA p) 0 ≤ lamH p * uo p - u p) →
      riskHazard2 m g ib lamA lamH u uo D D ≤ riskHazard2 m g ib lamA lamH u uo D e := by
  intro H
  have h1 := H 1 0 0 (fun _ => 0) (fun _ => 0) (fun _ => -1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (by simp)
    (by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard2, topSum_fin1, Fin.sum_univ_one] at h1

/-- **Control for `serve_all_least_of_margin`: `hmargin` is needed.** One party, `m = 1`, `g = ib = 0`,
`λ_A = λ_H = uo = 0`, `u = 1`, `D = 1`, `e = 0`: serving all has hazard `1`, refusing has `0`. -/
theorem serve_all_least_of_margin_needs_hmargin :
    ¬ ∀ (m : ℕ) (g ib : ℝ) (lamA lamH u uo D e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 ≤ g →
      (∀ p, e p ≤ D p) →
      riskHazard2 m g ib lamA lamH u uo D D ≤ riskHazard2 m g ib lamA lamH u uo D e := by
  intro H
  have h1 := H 1 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 0) (by simp)
    (by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard2, topSum_fin1, Fin.sum_univ_one] at h1

/-! ## Proposition 10.10 -/

/-- **Control for `install_order`: `hA` is needed.** `A_V = 0`, `R_V = 5`, `A_C = 2`, `R_C = 6`: V is strictly safer
(`0 < 2`), but its refusal does not beat C's service. -/
theorem install_order_needs_hA :
    ¬ ∀ (AV AC RV RC : ℝ), RV ≤ RC →
      (min AV RV < min AC RC ↔ RV < AC ∧ RV < RC) ∧ (min AC RC < min AV RV ↔ AC < RV ∧ AC < AV) := by
  intro H
  have h1 := (H 0 2 5 6 (by norm_num)).1
  norm_num [min_def] at h1

/-- **Control for `install_order`: `hR` is needed.** `A_C = 5`, `R_C = 0`, `A_V = 6`, `R_V = 3`: C is strictly safer
(`0 < 3`), but its service does not beat V's refusal. -/
theorem install_order_needs_hR :
    ¬ ∀ (AV AC RV RC : ℝ), AC ≤ AV →
      (min AV RV < min AC RC ↔ RV < AC ∧ RV < RC) ∧ (min AC RC < min AV RV ↔ AC < RV ∧ AC < AV) := by
  intro H
  have h1 := (H 6 5 3 0 (by norm_num)).2
  norm_num [min_def] at h1

/-- **Control for `coverage_switch_iff`: `hpos` is needed.** `mγ = 1`, `n uo = −2`, `λ_V = 1`, `ib_C = 0`, `n u = 0`:
`−1 < 0`, but `1 < 0 / (−1)` is false. -/
theorem coverage_switch_iff_needs_hpos :
    ¬ ∀ (mg nu nuo lamV ibC : ℝ), lamV * (mg + nuo) < mg * ibC + nu ↔ lamV < (mg * ibC + nu) / (mg + nuo) := by
  intro H
  have h1 := H 1 0 (-2) 1 0
  norm_num at h1

/-- **Control for `no_split`: `hA` is needed.** `A x = −x`, `R x = x`, the single pair `(1, 0)`, corner `(0, 0)`:
the corner gives `0`, the pair `−1`. -/
theorem no_split_needs_hA :
    ¬ ∀ (A R : ℝ → ℝ), Monotone R → ∀ (S : Set (ℝ × ℝ)) (i0 l0 : ℝ), (∀ x ∈ S, i0 ≤ x.1) → (∀ x ∈ S, l0 ≤ x.2) →
      ∀ x ∈ S, min (A i0) (R l0) ≤ min (A x.1) (R x.2) := by
  intro H
  have h1 := H (fun x => -x) (fun x => x) (fun _ _ h => h) {((1:ℝ), (0:ℝ))} 0 0
    (fun x hx => by simp only [Set.mem_singleton_iff] at hx; subst hx; norm_num)
    (fun x hx => by simp only [Set.mem_singleton_iff] at hx; subst hx; norm_num)
    ((1:ℝ), (0:ℝ)) (Set.mem_singleton _)
  norm_num [min_def] at h1

/-- **Control for `no_split`: `hR` is needed.** `A x = x`, `R x = −x`, the single pair `(0, 1)`, corner `(0, 0)`. -/
theorem no_split_needs_hR :
    ¬ ∀ (A R : ℝ → ℝ), Monotone A → ∀ (S : Set (ℝ × ℝ)) (i0 l0 : ℝ), (∀ x ∈ S, i0 ≤ x.1) → (∀ x ∈ S, l0 ≤ x.2) →
      ∀ x ∈ S, min (A i0) (R l0) ≤ min (A x.1) (R x.2) := by
  intro H
  have h1 := H (fun x => x) (fun x => -x) (fun _ _ h => h) {((0:ℝ), (1:ℝ))} 0 0
    (fun x hx => by simp only [Set.mem_singleton_iff] at hx; subst hx; norm_num)
    (fun x hx => by simp only [Set.mem_singleton_iff] at hx; subst hx; norm_num)
    ((0:ℝ), (1:ℝ)) (Set.mem_singleton _)
  norm_num [min_def] at h1

/-- **Control for `no_split`: `hi` is needed.** `A = R = id`, the single pair `(0, 5)`, `i0 = 1` above it, `l0 = 5`:
the corner gives `1`, the pair `0`. -/
theorem no_split_needs_hi :
    ¬ ∀ (A R : ℝ → ℝ), Monotone A → Monotone R → ∀ (S : Set (ℝ × ℝ)) (i0 l0 : ℝ), (∀ x ∈ S, l0 ≤ x.2) →
      ∀ x ∈ S, min (A i0) (R l0) ≤ min (A x.1) (R x.2) := by
  intro H
  have h1 := H (fun x => x) (fun x => x) (fun _ _ h => h) (fun _ _ h => h) {((0:ℝ), (5:ℝ))} 1 5
    (fun x hx => by simp only [Set.mem_singleton_iff] at hx; subst hx; norm_num)
    ((0:ℝ), (5:ℝ)) (Set.mem_singleton _)
  norm_num [min_def] at h1

/-- **Control for `no_split`: `hl` is needed.** `A = R = id`, the single pair `(5, 0)`, `i0 = 5`, `l0 = 1` above it. -/
theorem no_split_needs_hl :
    ¬ ∀ (A R : ℝ → ℝ), Monotone A → Monotone R → ∀ (S : Set (ℝ × ℝ)) (i0 l0 : ℝ), (∀ x ∈ S, i0 ≤ x.1) →
      ∀ x ∈ S, min (A i0) (R l0) ≤ min (A x.1) (R x.2) := by
  intro H
  have h1 := H (fun x => x) (fun x => x) (fun _ _ h => h) (fun _ _ h => h) {((5:ℝ), (0:ℝ))} 5 1
    (fun x hx => by simp only [Set.mem_singleton_iff] at hx; subst hx; norm_num)
    ((5:ℝ), (0:ℝ)) (Set.mem_singleton _)
  norm_num [min_def] at h1

/-- **Control for `veto_beats_every_check`: `hmg` is needed.** `mγ = −1`, `n u = 1`, `n uo = 0`, `λ_V = 0`, `s = 0`,
`ib = 1`: the veto beats the floor (`0 < 1`) but not `ib` (`0 < 0` is false). -/
theorem veto_beats_every_check_needs_hmg :
    ¬ ∀ (mg nu nuo lamV s ib : ℝ), s ≤ ib → lamV * (mg + nuo) < mg * s + nu → lamV * (mg + nuo) < mg * ib + nu := by
  intro H
  have h1 := H (-1) 1 0 0 0 1 (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `veto_beats_every_check`: `hs` is needed.** `mγ = 1`, `n u = n uo = 0`, `λ_V = 1/2`, `s = 1`,
`ib = 0`. -/
theorem veto_beats_every_check_needs_hs :
    ¬ ∀ (mg nu nuo lamV s ib : ℝ), 0 ≤ mg → lamV * (mg + nuo) < mg * s + nu → lamV * (mg + nuo) < mg * ib + nu := by
  intro H
  have h1 := H 1 0 0 (1/2) 1 0 (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `veto_beats_every_check`: `hV` is needed.** `mγ = 1`, `n u = n uo = 0`, `λ_V = 1`, `s = ib = 0`. -/
theorem veto_beats_every_check_needs_hV :
    ¬ ∀ (mg nu nuo lamV s ib : ℝ), 0 ≤ mg → s ≤ ib → lamV * (mg + nuo) < mg * ib + nu := by
  intro H
  have h1 := H 1 0 0 1 0 0 (by norm_num) (by norm_num)
  norm_num at h1

/-- **Control for `veto_equiv_iota`: `hmg` is needed.** `mγ = 0`, `U = 1`, `Uo = 0`, `λ_V = 0`, `ib = 0`: `0 < 1`,
but `0 + (0 − 1)/0 = 0 < 0` is false. -/
theorem veto_equiv_iota_needs_hmg :
    ¬ ∀ (mg U Uo lamV ib : ℝ), lamV * (mg + Uo) < mg * ib + U ↔ lamV + (lamV * Uo - U) / mg < ib := by
  intro H
  have h1 := H 0 1 0 0 0
  norm_num at h1

/-- **Control for `veto_worth_authorizers`: `hρ0` is needed.** `s = 0`, `ρ = 0`, `ι_V = 1/2`, `k = 0`: `1/2 < 1`, but
`log ρ = 0` and `0 < 0` is false. -/
theorem veto_worth_authorizers_needs_hρ0 :
    ¬ ∀ (s ρ ιV : ℝ) (k : ℕ), 0 ≤ s → s < 1 → ρ < 1 → s < ιV → ιV < 1 →
      (ιV < s + (1 - s) * ρ ^ k ↔ (k : ℝ) < Real.log ((ιV - s) / (1 - s)) / Real.log ρ) := by
  intro H
  have h1 := H 0 0 (1/2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.log_zero] at h1

/-- **Control for `veto_worth_authorizers`: `hρ1` is needed.** `s = 0`, `ρ = 1`, `ι_V = 1/2`, `k = 0`. -/
theorem veto_worth_authorizers_needs_hρ1 :
    ¬ ∀ (s ρ ιV : ℝ) (k : ℕ), 0 ≤ s → s < 1 → 0 < ρ → s < ιV → ιV < 1 →
      (ιV < s + (1 - s) * ρ ^ k ↔ (k : ℝ) < Real.log ((ιV - s) / (1 - s)) / Real.log ρ) := by
  intro H
  have h1 := H 0 1 (1/2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.log_one] at h1

/-- **Control for `veto_worth_authorizers`: `hι0` is needed.** `s = ι_V = 0`, `ρ = 1/2`, `k = 0`: `0 < 1`, but
`log 0 = 0` and `0 < 0` is false. (At `ι_V = s` the veto beats every finite number of authorizers; the formula's
right side is `+∞` in the extended reals.) -/
theorem veto_worth_authorizers_needs_hι0 :
    ¬ ∀ (s ρ ιV : ℝ) (k : ℕ), 0 ≤ s → s < 1 → 0 < ρ → ρ < 1 → ιV < 1 →
      (ιV < s + (1 - s) * ρ ^ k ↔ (k : ℝ) < Real.log ((ιV - s) / (1 - s)) / Real.log ρ) := by
  intro H
  have h1 := H 0 (1/2) 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.log_zero] at h1

/-- **Control for `veto_worth_authorizers`: `hs1` and `hι1` cannot both go.** Each is redundant given the other;
without both, `s = 2`, `ι_V = 5/2`, `ρ = 1/2`, `k = 0` gives false against true. -/
theorem veto_worth_authorizers_needs_hs1_or_hι1 :
    ¬ ∀ (s ρ ιV : ℝ) (k : ℕ), 0 ≤ s → 0 < ρ → ρ < 1 → s < ιV →
      (ιV < s + (1 - s) * ρ ^ k ↔ (k : ℝ) < Real.log ((ιV - s) / (1 - s)) / Real.log ρ) := by
  intro H
  have h1 := H 2 (1/2) (5/2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hl : Real.log (1/2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have h2 : ((5:ℝ)/2 - 2) / (1 - 2) = -(1/2) := by norm_num
  rw [h2, Real.log_neg_eq_log, div_self hl.ne] at h1
  norm_num at h1

/-! ## Partial coverage and the service floor -/

/-- **Control for `partial_veto_floor`: `hT` is needed.** Two parties, `m = 1`, `T` both of them, `g = ib = λ_0 = 1`,
`λ = D = 1`, `e = 0`: `2 > 1`. -/
theorem partial_veto_floor_needs_hT :
    ¬ ∀ (m : ℕ) (g ib lam0 : ℝ) (lam D e : Fin 2 → ℝ) (T : Finset (Fin 2)), 0 ≤ g → (∀ p ∈ T, lam p = lam0) →
      (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) →
      g * min ib lam0 * ∑ p ∈ T, D p ≤ topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := by
  intro H
  have h1 := H 1 1 1 1 (fun _ => 1) (fun _ => 1) (fun _ => 0) Finset.univ (by norm_num) (fun _ _ => rfl)
    (fun _ => le_refl _) (fun _ => by norm_num)
  norm_num [topSum_fin2, Fin.sum_univ_two, max_def, min_def] at h1

/-- **Control for `partial_veto_floor`: `hg` is needed.** One party, `g = −1`, `ib = 1`, `λ = λ_0 = 2`, `D = 1`,
`e = 0`: `−1 > −2`. -/
theorem partial_veto_floor_needs_hg :
    ¬ ∀ (m : ℕ) (g ib lam0 : ℝ) (lam D e : Fin 1 → ℝ) (T : Finset (Fin 1)), T.card = m →
      (∀ p ∈ T, lam p = lam0) → (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) →
      g * min ib lam0 * ∑ p ∈ T, D p ≤ topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := by
  intro H
  have h1 := H 1 (-1) 1 2 (fun _ => 2) (fun _ => 1) (fun _ => 0) Finset.univ (by simp) (fun _ _ => rfl)
    (fun _ => le_refl _) (fun _ => by norm_num)
  norm_num [topSum_fin1, Fin.sum_univ_one, min_def] at h1

/-- **Control for `partial_veto_floor`: `hlam` is needed.** One party, `g = ib = λ_0 = 1`, `λ = 0`, `D = 1`, `e = 0`:
`1 > 0`. -/
theorem partial_veto_floor_needs_hlam :
    ¬ ∀ (m : ℕ) (g ib lam0 : ℝ) (lam D e : Fin 1 → ℝ) (T : Finset (Fin 1)), T.card = m → 0 ≤ g →
      (∀ p, 0 ≤ e p) → (∀ p, e p ≤ D p) →
      g * min ib lam0 * ∑ p ∈ T, D p ≤ topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := by
  intro H
  have h1 := H 1 1 1 1 (fun _ => 0) (fun _ => 1) (fun _ => 0) Finset.univ (by simp) (by norm_num)
    (fun _ => le_refl _) (fun _ => by norm_num)
  norm_num [topSum_fin1, Fin.sum_univ_one, min_def] at h1

/-- **Control for `partial_veto_floor`: `he0` is needed.** One party, `g = 1`, `ib = 2`, `λ = λ_0 = 1`, `D = 0`,
`e = −1`: `0 > −1`. -/
theorem partial_veto_floor_needs_he0 :
    ¬ ∀ (m : ℕ) (g ib lam0 : ℝ) (lam D e : Fin 1 → ℝ) (T : Finset (Fin 1)), T.card = m → 0 ≤ g →
      (∀ p ∈ T, lam p = lam0) → (∀ p, e p ≤ D p) →
      g * min ib lam0 * ∑ p ∈ T, D p ≤ topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := by
  intro H
  have h1 := H 1 1 2 1 (fun _ => 1) (fun _ => 0) (fun _ => -1) Finset.univ (by simp) (by norm_num)
    (fun _ _ => rfl) (fun _ => by norm_num)
  norm_num [topSum_fin1, Fin.sum_univ_one, min_def] at h1

/-- **Control for `partial_veto_floor`: `heD` is needed.** One party, `g = ib = 1`, `λ = λ_0 = 2`, `D = 0`, `e = 1`:
`0 > −1`. -/
theorem partial_veto_floor_needs_heD :
    ¬ ∀ (m : ℕ) (g ib lam0 : ℝ) (lam D e : Fin 1 → ℝ) (T : Finset (Fin 1)), T.card = m → 0 ≤ g →
      (∀ p ∈ T, lam p = lam0) → (∀ p, 0 ≤ e p) →
      g * min ib lam0 * ∑ p ∈ T, D p ≤ topSum m (fun p => g * (ib * e p + lam p * (D p - e p))) := by
  intro H
  have h1 := H 1 1 1 2 (fun _ => 2) (fun _ => 0) (fun _ => 1) Finset.univ (by simp) (by norm_num)
    (fun _ _ => rfl) (fun _ => by norm_num)
  norm_num [topSum_fin1, Fin.sum_univ_one, min_def] at h1

/-- **Control for `service_floor_ge`: `hg` is needed.** One party, `m = 1`, `g = −1`, `ib = 1`, `φ = 0`,
`λ = u = uo = 0`, `D = e = 1`: `0 > −1`. -/
theorem service_floor_ge_needs_hg :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ ib → 0 ≤ φ → (∀ p, 0 ≤ lam p) → (∀ p, 0 ≤ u p) →
      (∀ p, 0 ≤ uo p) → (∀ p, 0 ≤ D p) → (∀ p, φ * D p ≤ e p) → (∀ p, e p ≤ D p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  intro H
  have h1 := H 1 (-1) 1 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) (by norm_num)
    (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard, topSum_fin1, Fin.sum_univ_one] at h1

/-- **Control for `service_floor_ge`: `hib` is needed.** One party, `m = 1`, `g = 1`, `ib = −1`, `φ = 0`,
`λ = u = uo = 0`, `D = e = 1`: `0 > −1`. -/
theorem service_floor_ge_needs_hib :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g → 0 ≤ φ → (∀ p, 0 ≤ lam p) → (∀ p, 0 ≤ u p) →
      (∀ p, 0 ≤ uo p) → (∀ p, 0 ≤ D p) → (∀ p, φ * D p ≤ e p) → (∀ p, e p ≤ D p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  intro H
  have h1 := H 1 1 (-1) 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 1) (by norm_num)
    (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard, topSum_fin1, Fin.sum_univ_one] at h1

/-- **Control for `service_floor_ge`: `hlam` is needed.** One party, `m = 1`, `g = 1`, `ib = 0`, `φ = 0`, `λ = −1`,
`u = uo = 0`, `D = 1`, `e = 0`: `0 > −1`. -/
theorem service_floor_ge_needs_hlam :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g → 0 ≤ ib → 0 ≤ φ → (∀ p, 0 ≤ u p) →
      (∀ p, 0 ≤ uo p) → (∀ p, 0 ≤ D p) → (∀ p, φ * D p ≤ e p) → (∀ p, e p ≤ D p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  intro H
  have h1 := H 1 1 0 0 (fun _ => -1) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard, topSum_fin1, Fin.sum_univ_one] at h1

/-- **Control for `service_floor_ge`: `hu` is needed.** One party, `m = 1`, `g = ib = φ = 0`, `λ = uo = 0`, `u = −1`,
`D = e = 1`: `0 > −1`. -/
theorem service_floor_ge_needs_hu :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g → 0 ≤ ib → 0 ≤ φ → (∀ p, 0 ≤ lam p) →
      (∀ p, 0 ≤ uo p) → (∀ p, 0 ≤ D p) → (∀ p, φ * D p ≤ e p) → (∀ p, e p ≤ D p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  intro H
  have h1 := H 1 0 0 0 (fun _ => 0) (fun _ => -1) (fun _ => 0) (fun _ => 1) (fun _ => 1) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard, topSum_fin1, Fin.sum_univ_one] at h1

/-- **Control for `service_floor_ge`: `huo` is needed.** One party, `m = 1`, `g = ib = φ = 0`, `λ = 1`, `u = 0`,
`uo = −1`, `D = 1`, `e = 0`: `0 > −1`. -/
theorem service_floor_ge_needs_huo :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g → 0 ≤ ib → 0 ≤ φ → (∀ p, 0 ≤ lam p) →
      (∀ p, 0 ≤ u p) → (∀ p, 0 ≤ D p) → (∀ p, φ * D p ≤ e p) → (∀ p, e p ≤ D p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  intro H
  have h1 := H 1 0 0 0 (fun _ => 1) (fun _ => 0) (fun _ => -1) (fun _ => 1) (fun _ => 0) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard, topSum_fin1, Fin.sum_univ_one] at h1

/-- **Control for `service_floor_ge`: `hlo` is needed.** One party, `m = 1`, `g = ib = φ = 1`, `λ = u = uo = 0`,
`D = 1`, `e = 0`: `1 > 0`. -/
theorem service_floor_ge_needs_hlo :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g → 0 ≤ ib → 0 ≤ φ → (∀ p, 0 ≤ lam p) →
      (∀ p, 0 ≤ u p) → (∀ p, 0 ≤ uo p) → (∀ p, 0 ≤ D p) → (∀ p, e p ≤ D p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  intro H
  have h1 := H 1 1 1 1 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard, topSum_fin1, Fin.sum_univ_one] at h1

/-- **Control for `service_floor_ge`: `hhi` is needed.** One party, `m = 1`, `g = 1`, `ib = φ = 0`, `λ = 1`,
`u = uo = 0`, `D = 0`, `e = 1`: `0 > −1`. -/
theorem service_floor_ge_needs_hhi :
    ¬ ∀ (m : ℕ) (g ib φ : ℝ) (lam u uo D e : Fin 1 → ℝ), 0 ≤ g → 0 ≤ ib → 0 ≤ φ → (∀ p, 0 ≤ lam p) →
      (∀ p, 0 ≤ u p) → (∀ p, 0 ≤ uo p) → (∀ p, 0 ≤ D p) → (∀ p, φ * D p ≤ e p) →
      φ * riskHazard m g ib lam u uo D D ≤ riskHazard m g ib lam u uo D e := by
  intro H
  have h1 := H 1 1 0 0 (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard, topSum_fin1, Fin.sum_univ_one] at h1

/-- **Control for `least_sym_floor`: `hm` is needed.** One party, `m = 2`, `g = ib = lam = 1`, `u0 = uo0 = 0`,
`φ = 0`, `e = 0`: the bound is `2`, the hazard `0`. -/
theorem least_sym_floor_needs_hm :
    ¬ ∀ (m : ℕ) (g ib lam u0 uo0 φ : ℝ) (e : Fin 1 → ℝ), 0 < Fintype.card (Fin 1) → 0 ≤ g → 0 ≤ φ → φ ≤ 1 →
      (∀ p, φ ≤ e p) → (∀ p, e p ≤ 1) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0)
          ((1 - φ) * (lam * (m * g + (Fintype.card (Fin 1) : ℝ) * uo0)) +
            φ * (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0)) ≤
        riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  intro H
  have h1 := H 2 1 1 1 0 0 0 (fun _ => 0) (by simp) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
  norm_num [riskHazard, topSum_two_fin1, Fin.sum_univ_one, min_def] at h1

/-- **Control for `least_sym_floor`: `hlo` is needed.** One party, `m = 1`, `g = ib = φ = 1`, `lam = u0 = uo0 = 0`,
`e = 0`: the bound is `1`, the hazard `0`. -/
theorem least_sym_floor_needs_hlo :
    ¬ ∀ (m : ℕ) (g ib lam u0 uo0 φ : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 < Fintype.card (Fin 1) →
      0 ≤ g → 0 ≤ φ → φ ≤ 1 → (∀ p, e p ≤ 1) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0)
          ((1 - φ) * (lam * (m * g + (Fintype.card (Fin 1) : ℝ) * uo0)) +
            φ * (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0)) ≤
        riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  intro H
  have h1 := H 1 1 1 0 0 0 1 (fun _ => 0) (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num)
  norm_num [riskHazard, topSum_fin1, Fin.sum_univ_one, min_def] at h1

/-- **Control for `least_sym_floor`: `hhi` is needed.** One party, `m = 1`, `g = ib = u0 = φ = 0`, `lam = uo0 = 1`,
`e = 2`: the bound is `0`, the hazard `−1`. -/
theorem least_sym_floor_needs_hhi :
    ¬ ∀ (m : ℕ) (g ib lam u0 uo0 φ : ℝ) (e : Fin 1 → ℝ), m ≤ Fintype.card (Fin 1) → 0 < Fintype.card (Fin 1) →
      0 ≤ g → 0 ≤ φ → φ ≤ 1 → (∀ p, φ ≤ e p) →
      min (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0)
          ((1 - φ) * (lam * (m * g + (Fintype.card (Fin 1) : ℝ) * uo0)) +
            φ * (m * g * ib + (Fintype.card (Fin 1) : ℝ) * u0)) ≤
        riskHazard m g ib (fun _ => lam) (fun _ => u0) (fun _ => uo0) (fun _ => 1) e := by
  intro H
  have h1 := H 1 0 0 1 0 1 0 (fun _ => 2) (by simp) (by simp) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num)
  norm_num [riskHazard, topSum_fin1, Fin.sum_univ_one, min_def] at h1

/-- **Control for `service_threshold`: `h` is needed.** `R_V = A_V = 0`, `A_C = φ = 1`: `0 < 1`, but `1 < 1/0 = 0` is
false. -/
theorem service_threshold_needs_h :
    ¬ ∀ (AV AC RV φ : ℝ), (1 - φ) * RV + φ * AV < AC ↔ φ < (AC - RV) / (AV - RV) := by
  intro H
  have h1 := H 0 1 0 1
  norm_num at h1

/-- **Control for `lex_second_key_only_ties`: `hxy` is needed.** Equal first keys and equal second keys: neither is
strictly before the other. -/
theorem lex_second_key_only_ties_needs_hxy :
    ¬ ∀ (h k₁ k₂ : Fin 1 → ℝ) (x y : Fin 1),
      toLex (h x, k₁ x) < toLex (h y, k₁ y) ∧ toLex (h x, k₂ x) < toLex (h y, k₂ y) := by
  intro H
  exact lt_irrefl _ (H (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 0).1

/-! ## An unbounded horizon -/

/-- (helper) A nonzero constant sequence is not summable. -/
theorem not_summable_const (c : ℝ) (hc : c ≠ 0) : ¬ Summable (fun _ : ℕ => c) :=
  fun hs => hc ((summable_const_iff c).mp hs)

/-- (helper) A sequence that is `0` everywhere is summable. -/
theorem summable_zero_fun (f : ℕ → ℝ) (hf : ∀ t, f t = 0) : Summable f := by
  have h : f = 0 := funext hf
  rw [h]
  exact summable_zero

/-- (helper) One unit of use per round has unbounded partial sums. -/
theorem unbounded_one : ∀ M : ℝ, ∃ t : ℕ, M < ∑ _i ∈ Finset.range (t + 1), (1 : ℝ) := by
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨n, ?_⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  linarith

/-- (helper) The series `Σ 1/(t + 1)` diverges. -/
theorem not_summable_inv_succ : ¬ Summable (fun t : ℕ => 1 / ((t : ℝ) + 1)) := by
  intro h
  have h2 : Summable (fun t : ℕ => 1 / (((t + 1 : ℕ)) : ℝ)) := h.congr (fun t => by push_cast; rfl)
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp h2)

/-- **Control for `floor_needs_serve_channel`: `hφ` is needed.** `φ = 0`, `H = 0`, `A = 1`. -/
theorem floor_needs_serve_channel_needs_hφ :
    ¬ ∀ (H A : ℕ → ℝ) (φ : ℝ), (∀ t, 0 ≤ A t) → (∀ t, φ * A t ≤ H t) → ¬ Summable A → ¬ Summable H := by
  intro H
  exact H (fun _ => 0) (fun _ => 1) 0 (fun _ => by norm_num) (fun _ => by norm_num)
    (not_summable_const 1 one_ne_zero) (summable_zero_fun _ (fun _ => rfl))

/-- **Control for `floor_needs_serve_channel`: `hA` is needed.** `φ = 1`, `H = 0`, `A = −1`. -/
theorem floor_needs_serve_channel_needs_hA :
    ¬ ∀ (H A : ℕ → ℝ) (φ : ℝ), 0 < φ → (∀ t, φ * A t ≤ H t) → ¬ Summable A → ¬ Summable H := by
  intro H
  exact H (fun _ => 0) (fun _ => -1) 1 one_pos (fun _ => by norm_num)
    (not_summable_const (-1) (by norm_num)) (summable_zero_fun _ (fun _ => rfl))

/-- **Control for `floor_needs_serve_channel`: `hH` is needed.** `φ = 1`, `H = 0`, `A = 1`. -/
theorem floor_needs_serve_channel_needs_hH :
    ¬ ∀ (H A : ℕ → ℝ) (φ : ℝ), 0 < φ → (∀ t, 0 ≤ A t) → ¬ Summable A → ¬ Summable H := by
  intro H
  exact H (fun _ => 0) (fun _ => 1) 1 one_pos (fun _ => zero_le_one)
    (not_summable_const 1 one_ne_zero) (summable_zero_fun _ (fun _ => rfl))

/-- **Control for `floor_needs_serve_channel`: `hnot` is needed.** `φ = 1`, `H = A = 0`. -/
theorem floor_needs_serve_channel_needs_hnot :
    ¬ ∀ (H A : ℕ → ℝ) (φ : ℝ), 0 < φ → (∀ t, 0 ≤ A t) → (∀ t, φ * A t ≤ H t) → ¬ Summable H := by
  intro H
  exact H (fun _ => 0) (fun _ => 0) 1 one_pos (fun _ => le_rfl) (fun _ => by norm_num)
    (summable_zero_fun _ (fun _ => rfl))

/-- **Control for `summable_min`: `hA` is needed.** `A = −1`, `R = 0`. -/
theorem summable_min_needs_hA :
    ¬ ∀ (A R : ℕ → ℝ), (∀ t, 0 ≤ R t) → (Summable A ∨ Summable R) → Summable (fun t => min (A t) (R t)) := by
  intro H
  have h1 := H (fun _ => -1) (fun _ => 0) (fun _ => le_rfl) (Or.inr (summable_zero_fun _ (fun _ => rfl)))
  have h2 : (fun t : ℕ => min ((fun _ : ℕ => (-1 : ℝ)) t) ((fun _ : ℕ => (0 : ℝ)) t)) = fun _ => -1 := by
    funext t
    exact min_eq_left (by norm_num)
  rw [h2] at h1
  exact not_summable_const (-1) (by norm_num) h1

/-- **Control for `summable_min`: `hR` is needed.** `A = 0`, `R = −1`. -/
theorem summable_min_needs_hR :
    ¬ ∀ (A R : ℕ → ℝ), (∀ t, 0 ≤ A t) → (Summable A ∨ Summable R) → Summable (fun t => min (A t) (R t)) := by
  intro H
  have h1 := H (fun _ => 0) (fun _ => -1) (fun _ => le_rfl) (Or.inl (summable_zero_fun _ (fun _ => rfl)))
  have h2 : (fun t : ℕ => min ((fun _ : ℕ => (0 : ℝ)) t) ((fun _ : ℕ => (-1 : ℝ)) t)) = fun _ => -1 := by
    funext t
    exact min_eq_right (by norm_num)
  rw [h2] at h1
  exact not_summable_const (-1) (by norm_num) h1

/-- **Control for `summable_min`: `h` is needed.** `A = R = 1`. -/
theorem summable_min_needs_h :
    ¬ ∀ (A R : ℕ → ℝ), (∀ t, 0 ≤ A t) → (∀ t, 0 ≤ R t) → Summable (fun t => min (A t) (R t)) := by
  intro H
  have h1 := H (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one)
  have h2 : (fun t : ℕ => min ((fun _ : ℕ => (1 : ℝ)) t) ((fun _ : ℕ => (1 : ℝ)) t)) = fun _ => 1 := by
    funext t
    exact min_self _
  rw [h2] at h1
  exact not_summable_const 1 one_ne_zero h1

/-- **Control for `valid_bound_ge`: `hd0` is needed.** `d = −1`, `E = 1`, `b = 1`: `1 − (−1) = 2 > 1`. -/
theorem valid_bound_ge_needs_hd0 :
    ¬ ∀ (d E b : ℝ), d < 1 → 0 < E → (∀ u : ℝ, 0 ≤ u → u < 1 → d < (1 - u) ^ E → u ≤ b) →
      1 - d ^ (1 / E) ≤ b := by
  intro H
  have h1 := H (-1) 1 1 (by norm_num) (by norm_num) (fun u _ hu1 _ => hu1.le)
  norm_num [Real.rpow_one] at h1

/-- **Control for `valid_bound_ge`: `hd1` is needed.** `d = 1`, `E = 1`, `b = −1`: `hvalid` holds vacuously, and
`1 − 1 = 0 > −1`. -/
theorem valid_bound_ge_needs_hd1 :
    ¬ ∀ (d E b : ℝ), 0 < d → 0 < E → (∀ u : ℝ, 0 ≤ u → u < 1 → d < (1 - u) ^ E → u ≤ b) →
      1 - d ^ (1 / E) ≤ b := by
  intro H
  have h1 := H 1 1 (-1) (by norm_num) (by norm_num) (fun u hu0 _ hd => by rw [Real.rpow_one] at hd; linarith)
  norm_num [Real.rpow_one, Real.one_rpow] at h1

/-- **Control for `valid_bound_ge`: `hvalid` is needed.** `d = 1/2`, `E = 1`, `b = 0`. -/
theorem valid_bound_ge_needs_hvalid :
    ¬ ∀ (d E b : ℝ), 0 < d → d < 1 → 0 < E → 1 - d ^ (1 / E) ≤ b := by
  intro H
  have h1 := H (1/2) 1 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num [Real.rpow_one] at h1

/-- **Control for `clean_record_bound`: `hd0` is needed.** `d = −4`, `E = 1/2`: the left side is positive, the right
side is `1 − (−4)^2 = −15`. -/
theorem clean_record_bound_needs_hd0 :
    ¬ ∀ (d E : ℝ), d < 1 → 0 < E → Real.log (1 / d) / (E + Real.log (1 / d)) ≤ 1 - d ^ (1 / E) := by
  intro H
  have h1 := H (-4) (1/2) (by norm_num) (by norm_num)
  have hl2 := Real.log_two_gt_d9
  have h4 : Real.log (1 / (-4 : ℝ)) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, Real.log_neg_eq_log, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hr : (-4 : ℝ) ^ (1 / (1 / 2 : ℝ)) = 16 := by
    rw [show (1 : ℝ) / (1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h4, hr] at h1
  have hb : (1 / 2 : ℝ) + -(2 * Real.log 2) < 0 := by linarith
  have hnn : 0 ≤ -(2 * Real.log 2) / ((1 / 2 : ℝ) + -(2 * Real.log 2)) :=
    div_nonneg_of_nonpos (by linarith) hb.le
  linarith

/-- **Control for `clean_record_bound`: `hd1` is needed.** `d = e`, `E = 1`: the left side is `−1/0 = 0`, the right
side `1 − e < 0`. -/
theorem clean_record_bound_needs_hd1 :
    ¬ ∀ (d E : ℝ), 0 < d → 0 < E → Real.log (1 / d) / (E + Real.log (1 / d)) ≤ 1 - d ^ (1 / E) := by
  intro H
  have h1 := H (Real.exp 1) 1 (Real.exp_pos 1) (by norm_num)
  have hl : Real.log (1 / Real.exp 1) = -1 := by rw [one_div, Real.log_inv, Real.log_exp]
  rw [hl] at h1
  norm_num [Real.rpow_one] at h1

/-- **Control for `clean_record_bound`: `hE` is needed.** `d = 1/2`, `E = 0`: the left side is `1`, the right side
`1 − d^0 = 0`. -/
theorem clean_record_bound_needs_hE :
    ¬ ∀ (d E : ℝ), 0 < d → d < 1 → Real.log (1 / d) / (E + Real.log (1 / d)) ≤ 1 - d ^ (1 / E) := by
  intro H
  have h1 := H (1/2) 0 (by norm_num) (by norm_num)
  have hl : Real.log (1 / (1 / 2 : ℝ)) ≠ 0 := by
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
    exact (Real.log_pos (by norm_num)).ne'
  rw [zero_add, div_self hl, div_zero, Real.rpow_zero] at h1
  norm_num at h1

/-- **Control for `abel_dini`: `hunb` is needed** (by `abel_dini_needs_unbounded`). -/
theorem abel_dini_needs_hunb :
    ¬ ∀ (a : ℕ → ℝ) (c : ℝ), 0 < c → (∀ t, 0 ≤ a t) →
      ¬ Summable (fun t => a t / (c + ∑ i ∈ Finset.range (t + 1), a i)) := by
  intro H
  exact H (fun t => if t = 0 then (1 : ℝ) else 0) 1 one_pos (fun t => by split_ifs <;> norm_num)
    abel_dini_needs_unbounded

/-- **Control for `summable_of_bounded_use`: `hc` is needed.** `c = −1`, `a t = (1/2)^(t+1)`, `B = 1`: every term is
`−1`. -/
theorem summable_of_bounded_use_needs_hc :
    ¬ ∀ (a : ℕ → ℝ) (c B : ℝ), (∀ t, 0 ≤ a t) → (∀ t, ∑ i ∈ Finset.range (t + 1), a i ≤ B) →
      Summable (fun t => a t / (c + ∑ i ∈ Finset.range (t + 1), a i)) := by
  intro H
  have hs : ∀ n : ℕ, ∑ i ∈ Finset.range n, ((1 : ℝ) / 2) ^ (i + 1) = 1 - (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have h1 := H (fun t => ((1 : ℝ) / 2) ^ (t + 1)) (-1) 1 (fun t => by positivity)
    (fun t => by
      rw [hs]
      have : (0 : ℝ) < (1 / 2) ^ (t + 1) := by positivity
      linarith)
  have h2 : (fun t : ℕ => ((1 : ℝ) / 2) ^ (t + 1) / (-1 + ∑ i ∈ Finset.range (t + 1), ((1 : ℝ) / 2) ^ (i + 1))) =
      fun _ => -1 := by
    funext t
    rw [hs]
    have : (0 : ℝ) < (1 / 2) ^ (t + 1) := by positivity
    rw [show (-1 : ℝ) + (1 - (1 / 2) ^ (t + 1)) = -((1 / 2) ^ (t + 1)) by ring, div_neg, div_self this.ne']
  have h3 : Summable (fun _ : ℕ => (-1 : ℝ)) := by
    rw [← h2]
    exact h1
  exact not_summable_const (-1) (by norm_num) h3

/-- **Control for `summable_of_bounded_use`: `ha` is needed.** `c = 1`, `a = −1`, `B = 0`: the terms are `1/t`. -/
theorem summable_of_bounded_use_needs_ha :
    ¬ ∀ (a : ℕ → ℝ) (c B : ℝ), 0 < c → (∀ t, ∑ i ∈ Finset.range (t + 1), a i ≤ B) →
      Summable (fun t => a t / (c + ∑ i ∈ Finset.range (t + 1), a i)) := by
  intro H
  have h1 := H (fun _ => -1) 1 0 one_pos (fun t => by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have : (0 : ℝ) ≤ (t : ℝ) := by positivity
    linarith)
  have h2 : ∀ t : ℕ, (-1 : ℝ) / (1 + ∑ i ∈ Finset.range (t + 1), (-1 : ℝ)) = 1 / (t : ℝ) := by
    intro t
    have hs : ∑ i ∈ Finset.range (t + 1), (-1 : ℝ) = -((t : ℝ) + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [hs, show (1 : ℝ) + -((t : ℝ) + 1) = -(t : ℝ) by ring, div_neg, neg_div, neg_neg]
  have h3 : Summable (fun t : ℕ => 1 / (t : ℝ)) := by
    rw [← funext h2]
    exact h1
  exact Real.not_summable_one_div_natCast h3

/-- **Control for `summable_of_bounded_use`: `hB` is needed.** `c = 1`, `a = 1`: the terms are `1/(t + 2)`. -/
theorem summable_of_bounded_use_needs_hB :
    ¬ ∀ (a : ℕ → ℝ) (c : ℝ), 0 < c → (∀ t, 0 ≤ a t) →
      Summable (fun t => a t / (c + ∑ i ∈ Finset.range (t + 1), a i)) := by
  intro H
  have h1 := H (fun _ => 1) 1 one_pos (fun _ => zero_le_one)
  have h2 : ∀ t : ℕ, (1 : ℝ) / (1 + ∑ i ∈ Finset.range (t + 1), (1 : ℝ)) = 1 / (((t + 2 : ℕ)) : ℝ) := by
    intro t
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have h3 : Summable (fun t : ℕ => 1 / (((t + 2 : ℕ)) : ℝ)) := by
    rw [← funext h2]
    exact h1
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 2).mp h3)

/-- **Control for `evidence_must_outgrow_use`: `hu0` is needed.** `u0 = 0`, `ū = 0`, `e = 1`, `L = K = 1`, `E0 = 0`. -/
theorem evidence_must_outgrow_use_needs_hu0 :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 L E0 K : ℝ), 0 < L → 0 ≤ E0 → 0 < K → (∀ t, 0 ≤ e t) →
      (∀ t, min u0 (L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)) ≤ ubar t) →
      (∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range (t + 1), e i) →
      ¬ Summable (fun t => e t * ubar t) := by
  intro H
  exact H (fun _ => 1) (fun _ => 0) 0 1 0 1 one_pos le_rfl one_pos (fun _ => zero_le_one)
    (fun _ => min_le_left _ _) unbounded_one (summable_zero_fun _ (fun _ => by norm_num))

/-- **Control for `evidence_must_outgrow_use`: `hL` is needed.** `L = 0`, `ū = 0`, `e = 1`, `u0 = K = 1`, `E0 = 0`. -/
theorem evidence_must_outgrow_use_needs_hL :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 L E0 K : ℝ), 0 < u0 → 0 ≤ E0 → 0 < K → (∀ t, 0 ≤ e t) →
      (∀ t, min u0 (L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)) ≤ ubar t) →
      (∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range (t + 1), e i) →
      ¬ Summable (fun t => e t * ubar t) := by
  intro H
  exact H (fun _ => 1) (fun _ => 0) 1 0 0 1 one_pos le_rfl one_pos (fun _ => zero_le_one)
    (fun _ => by rw [zero_div]; exact min_le_right _ _) unbounded_one
    (summable_zero_fun _ (fun _ => by norm_num))

/-- **Control for `evidence_must_outgrow_use`: `hK` is needed.** `K = −1`, `ū = 0`, `e = 1`, `u0 = L = 1`, `E0 = 0`:
the bound `1/(1 − (t + 1))` is at most `0`. -/
theorem evidence_must_outgrow_use_needs_hK :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 L E0 K : ℝ), 0 < u0 → 0 < L → 0 ≤ E0 → (∀ t, 0 ≤ e t) →
      (∀ t, min u0 (L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)) ≤ ubar t) →
      (∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range (t + 1), e i) →
      ¬ Summable (fun t => e t * ubar t) := by
  intro H
  exact H (fun _ => 1) (fun _ => 0) 1 1 0 (-1) one_pos one_pos le_rfl (fun _ => zero_le_one)
    (fun t => by
      refine (min_le_right _ _).trans (div_nonpos_of_nonneg_of_nonpos zero_le_one ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      have : (0 : ℝ) ≤ (t : ℝ) := by positivity
      linarith)
    unbounded_one (summable_zero_fun _ (fun _ => by norm_num))

/-- **Control for `evidence_must_outgrow_use`: `hbound` is needed.** `ū = 0`, `e = 1`, `u0 = L = K = 1`, `E0 = 0`. -/
theorem evidence_must_outgrow_use_needs_hbound :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 L E0 K : ℝ), 0 < u0 → 0 < L → 0 ≤ E0 → 0 < K → (∀ t, 0 ≤ e t) →
      (∀ M : ℝ, ∃ t : ℕ, M < ∑ i ∈ Finset.range (t + 1), e i) →
      ¬ Summable (fun t => e t * ubar t) := by
  intro H
  exact H (fun _ => 1) (fun _ => 0) 1 1 0 1 one_pos one_pos le_rfl one_pos (fun _ => zero_le_one)
    unbounded_one (summable_zero_fun _ (fun _ => by norm_num))

/-- **Control for `evidence_must_outgrow_use`: `hunb` is needed.** `e = 0`, `ū = 1`, `u0 = L = K = 1`, `E0 = 0`. -/
theorem evidence_must_outgrow_use_needs_hunb :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 L E0 K : ℝ), 0 < u0 → 0 < L → 0 ≤ E0 → 0 < K → (∀ t, 0 ≤ e t) →
      (∀ t, min u0 (L / (L + E0 + K * ∑ i ∈ Finset.range (t + 1), e i)) ≤ ubar t) →
      ¬ Summable (fun t => e t * ubar t) := by
  intro H
  exact H (fun _ => 0) (fun _ => 1) 1 1 0 1 one_pos one_pos le_rfl one_pos (fun _ => le_rfl)
    (fun _ => min_le_left _ _) (summable_zero_fun _ (fun _ => by norm_num))

/-- **Control for `quadratic_evidence_summable`: `hxs0` is needed.** `x = 0`, `L = n0 = 1`, `xs t = −(t + 1)`,
`r t = 1/(t + 1)^2`: the terms are `−1/(t + 1)`. -/
theorem quadratic_evidence_summable_needs_hxs0 :
    ¬ ∀ (x L n0 : ℝ) (xs r : ℕ → ℝ), 0 ≤ x → 0 ≤ L → 0 < n0 → (∀ t, xs t ≤ x) → (∀ t, 0 ≤ r t) →
      (∀ t, r t ≤ L / (n0 * ((t : ℝ) + 1) ^ 2)) →
      Summable (fun t => xs t * r t) ∧ ∑' t, xs t * r t ≤ x * L * (Real.pi ^ 2 / 6) / n0 := by
  intro H
  have h1 := (H 0 1 1 (fun t => -((t : ℝ) + 1)) (fun t => 1 / ((t : ℝ) + 1) ^ 2) le_rfl zero_le_one one_pos
    (fun t => by
      have : (0 : ℝ) ≤ (t : ℝ) := by positivity
      linarith)
    (fun t => by positivity) (fun t => le_of_eq (by rw [one_mul]))).1
  refine not_summable_inv_succ (h1.neg.congr (fun t => ?_))
  have ht : (t : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **Control for `quadratic_evidence_summable`: `hxs` is needed.** `x = 0`, `L = n0 = 1`, `xs t = t + 1`,
`r t = 1/(t + 1)^2`: the terms are `1/(t + 1)`. -/
theorem quadratic_evidence_summable_needs_hxs :
    ¬ ∀ (x L n0 : ℝ) (xs r : ℕ → ℝ), 0 ≤ x → 0 ≤ L → 0 < n0 → (∀ t, 0 ≤ xs t) → (∀ t, 0 ≤ r t) →
      (∀ t, r t ≤ L / (n0 * ((t : ℝ) + 1) ^ 2)) →
      Summable (fun t => xs t * r t) ∧ ∑' t, xs t * r t ≤ x * L * (Real.pi ^ 2 / 6) / n0 := by
  intro H
  have h1 := (H 0 1 1 (fun t => (t : ℝ) + 1) (fun t => 1 / ((t : ℝ) + 1) ^ 2) le_rfl zero_le_one one_pos
    (fun t => by positivity) (fun t => by positivity) (fun t => le_of_eq (by rw [one_mul]))).1
  refine not_summable_inv_succ (h1.congr (fun t => ?_))
  have ht : (t : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **Control for `quadratic_evidence_summable`: `hr0` is needed.** `x = L = n0 = 1`, `xs = 1`, `r t = −1/(t + 1)`. -/
theorem quadratic_evidence_summable_needs_hr0 :
    ¬ ∀ (x L n0 : ℝ) (xs r : ℕ → ℝ), 0 ≤ x → 0 ≤ L → 0 < n0 → (∀ t, 0 ≤ xs t) → (∀ t, xs t ≤ x) →
      (∀ t, r t ≤ L / (n0 * ((t : ℝ) + 1) ^ 2)) →
      Summable (fun t => xs t * r t) ∧ ∑' t, xs t * r t ≤ x * L * (Real.pi ^ 2 / 6) / n0 := by
  intro H
  have h1 := (H 1 1 1 (fun _ => 1) (fun t => -1 / ((t : ℝ) + 1)) zero_le_one zero_le_one one_pos
    (fun _ => zero_le_one) (fun _ => le_rfl)
    (fun t => by
      have h0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) h0.le).trans (by positivity))).1
  exact not_summable_inv_succ (h1.neg.congr (fun t => by ring))

/-- **Control for `quadratic_evidence_summable`: `hr` is needed.** `x = L = n0 = 1`, `xs = 1`, `r t = 1/(t + 1)`. -/
theorem quadratic_evidence_summable_needs_hr :
    ¬ ∀ (x L n0 : ℝ) (xs r : ℕ → ℝ), 0 ≤ x → 0 ≤ L → 0 < n0 → (∀ t, 0 ≤ xs t) → (∀ t, xs t ≤ x) →
      (∀ t, 0 ≤ r t) →
      Summable (fun t => xs t * r t) ∧ ∑' t, xs t * r t ≤ x * L * (Real.pi ^ 2 / 6) / n0 := by
  intro H
  have h1 := (H 1 1 1 (fun _ => 1) (fun t => 1 / ((t : ℝ) + 1)) zero_le_one zero_le_one one_pos
    (fun _ => zero_le_one) (fun _ => le_rfl) (fun t => by positivity)).1
  exact not_summable_inv_succ (h1.congr (fun t => by ring))

/-- **Control for `veto_threshold_exact`: `hf` is needed.** `f x = 1 − |x − 1|`, `c = 1/2`: `f < c` on `[0, 1/2)`
and on `(3/2, ∞)`, which is no interval `[0, t)`. -/
theorem veto_threshold_exact_needs_hf :
    ¬ ∀ (f : ℝ → ℝ), Continuous f → ∀ c : ℝ, f 0 < c → (∃ x, c ≤ f x) →
      ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 ≤ x → (f x < c ↔ x < t) := by
  intro H
  obtain ⟨t, -, ht⟩ := H (fun x => 1 - |x - 1|) (by fun_prop) (1/2) (by norm_num) ⟨1, by norm_num⟩
  have h1 := ht 1 zero_le_one
  have h2 := ht 2 (by norm_num)
  norm_num at h1 h2
  linarith

/-- **Control for `veto_threshold_exact`: `hc` is needed.** `f x = 1` for `x > 1`, else `0`; `c = 1`: `f < c` on
`[0, 1]`, a closed interval. -/
theorem veto_threshold_exact_needs_hc :
    ¬ ∀ (f : ℝ → ℝ), Monotone f → ∀ c : ℝ, f 0 < c → (∃ x, c ≤ f x) →
      ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 ≤ x → (f x < c ↔ x < t) := by
  intro H
  obtain ⟨t, -, ht⟩ := H (fun x => if 1 < x then (1 : ℝ) else 0)
    (fun a b hab => by
      dsimp only
      split_ifs <;> linarith) 1 (by norm_num) ⟨2, by norm_num⟩
  have h1 := (ht 1 zero_le_one).mp (by norm_num)
  have h2 := ht ((1 + t) / 2) (by linarith)
  have h3 := h2.mpr (by linarith)
  norm_num [show (1 : ℝ) < (1 + t) / 2 by linarith] at h3

/-- **Control for `veto_threshold_exact`: `h0` is needed.** `f = id`, `c = 0`: no share beats the rival, and no
`t > 0` works. -/
theorem veto_threshold_exact_needs_h0 :
    ¬ ∀ (f : ℝ → ℝ), Monotone f → Continuous f → ∀ c : ℝ, (∃ x, c ≤ f x) →
      ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 ≤ x → (f x < c ↔ x < t) := by
  intro H
  obtain ⟨t, ht0, ht⟩ := H (fun x => x) (fun _ _ h => h) continuous_id 0 ⟨0, le_rfl⟩
  exact lt_irrefl (0 : ℝ) ((ht 0 le_rfl).mpr ht0)

/-- **Control for `veto_threshold_exact`: `h1` is needed.** `f = 0`, `c = 1`: every share beats the rival, and no
finite `t` works. -/
theorem veto_threshold_exact_needs_h1 :
    ¬ ∀ (f : ℝ → ℝ), Monotone f → Continuous f → ∀ c : ℝ, f 0 < c →
      ∃ t : ℝ, 0 < t ∧ ∀ x : ℝ, 0 ≤ x → (f x < c ↔ x < t) := by
  intro H
  obtain ⟨t, ht0, ht⟩ := H (fun _ => 0) (fun _ _ _ => le_rfl) continuous_const 1 (by norm_num)
  exact lt_irrefl t ((ht t ht0.le).mp (by norm_num))

/-- **Control for `certified_total_summable`: `he` is needed.** `e = (−1, 0, 0, …)`, `ū = 0`, `u0 = 1`: `0 > −1`. -/
theorem certified_total_summable_needs_he :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 : ℝ), (∀ t, 0 ≤ ubar t) → (∀ t, ubar t ≤ u0) → Summable e →
      Summable (fun t => e t * ubar t) ∧ ∑' t, e t * ubar t ≤ u0 * ∑' t, e t := by
  intro H
  have hs : HasSum (fun t : ℕ => if t = 0 then (-1 : ℝ) else 0) (-1) := hasSum_ite_eq 0 (-1)
  have h1 := (H (fun t => if t = 0 then (-1 : ℝ) else 0) (fun _ => 0) 1 (fun _ => le_rfl)
    (fun _ => zero_le_one) hs.summable).2
  rw [hs.tsum_eq] at h1
  norm_num at h1

/-- **Control for `certified_total_summable`: `hu` is needed.** `e t = (1/2)^t`, `ū t = −2^t`, `u0 = 0`: every term
is `−1`. -/
theorem certified_total_summable_needs_hu :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 : ℝ), (∀ t, 0 ≤ e t) → (∀ t, ubar t ≤ u0) → Summable e →
      Summable (fun t => e t * ubar t) ∧ ∑' t, e t * ubar t ≤ u0 * ∑' t, e t := by
  intro H
  have h1 := (H (fun t => ((1 : ℝ) / 2) ^ t) (fun t => -(2 : ℝ) ^ t) 0 (fun t => by positivity)
    (fun t => by
      have : (0 : ℝ) < 2 ^ t := by positivity
      linarith) summable_geometric_two).1
  have h2 : (fun t : ℕ => ((1 : ℝ) / 2) ^ t * -(2 : ℝ) ^ t) = fun _ => -1 := by
    funext t
    rw [mul_neg, ← mul_pow]
    norm_num
  have h3 : Summable (fun _ : ℕ => (-1 : ℝ)) := by
    rw [← h2]
    exact h1
  exact not_summable_const (-1) (by norm_num) h3

/-- **Control for `certified_total_summable`: `hle` is needed.** `e t = (1/2)^t`, `ū t = 2^t`, `u0 = 0`: every term
is `1`. -/
theorem certified_total_summable_needs_hle :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 : ℝ), (∀ t, 0 ≤ e t) → (∀ t, 0 ≤ ubar t) → Summable e →
      Summable (fun t => e t * ubar t) ∧ ∑' t, e t * ubar t ≤ u0 * ∑' t, e t := by
  intro H
  have h1 := (H (fun t => ((1 : ℝ) / 2) ^ t) (fun t => (2 : ℝ) ^ t) 0 (fun t => by positivity)
    (fun t => by positivity) summable_geometric_two).1
  have h2 : (fun t : ℕ => ((1 : ℝ) / 2) ^ t * (2 : ℝ) ^ t) = fun _ => 1 := by
    funext t
    rw [← mul_pow]
    norm_num
  have h3 : Summable (fun _ : ℕ => (1 : ℝ)) := by
    rw [← h2]
    exact h1
  exact not_summable_const 1 one_ne_zero h3

/-- **Control for `certified_total_summable`: `hsum` is needed.** `e = ū = u0 = 1`. -/
theorem certified_total_summable_needs_hsum :
    ¬ ∀ (e ubar : ℕ → ℝ) (u0 : ℝ), (∀ t, 0 ≤ e t) → (∀ t, 0 ≤ ubar t) → (∀ t, ubar t ≤ u0) →
      Summable (fun t => e t * ubar t) ∧ ∑' t, e t * ubar t ≤ u0 * ∑' t, e t := by
  intro H
  have h1 := (H (fun _ => 1) (fun _ => 1) 1 (fun _ => zero_le_one) (fun _ => zero_le_one) (fun _ => le_rfl)).1
  have h2 : (fun _ : ℕ => (1 : ℝ) * 1) = fun _ => 1 := by
    funext t
    exact mul_one 1
  have h3 : Summable (fun _ : ℕ => (1 : ℝ)) := by
    rw [← h2]
    exact h1
  exact not_summable_const 1 one_ne_zero h3

/-! ## Boundary cases of Proposition 10.10

At `mγ = 1`, `U = 0`, `s = 0.1`, `ρ = 0.5` and a rival hazard `0.1`, the veto matches the
infinite-review limit, while `0.1 + 0.9·0.5^k` exceeds it for every finite `k`. The first control shows that the
premise of `veto_beats_every_check` is sufficient and not necessary: at that boundary the veto beats every finite
number of authorizers, though it does not beat the floor strictly. `veto_beats_all_k_iff` gives
the exact condition. `no_split` gives a lower bound only; the second control shows that the corner value need not be
reached by any design without endpoint witnesses, and `no_split_attained` adds them. -/

/-- **Control at the boundary of Proposition 10.10(c): beating every finite `k` does not need `hV`.** The instance:
`mγ = 1`, `n u = n uo = 0`, `λ_V = s = 1/10`, `ρ = 1/2`. -/
theorem veto_every_k_without_strict_floor :
    ¬ ∀ (mg nu nuo lamV s ρ : ℝ), 0 < mg → 0 ≤ s → s < 1 → 0 < ρ → ρ < 1 →
      (∀ k : ℕ, lamV * (mg + nuo) < mg * (s + (1 - s) * ρ ^ k) + nu) → lamV * (mg + nuo) < mg * s + nu := by
  intro H
  have h1 := H 1 0 0 (1/10) (1/10) (1/2) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun k => by
      have : (0 : ℝ) < (1 / 2) ^ k := by positivity
      linarith)
  norm_num at h1

/-- **Proposition 10.10(c), exact form.** With `m γ > 0`, `s < 1` and `0 < ρ < 1`, the veto's refusal beats serving at
the escape chance `s + (1 − s) ρ^k` of every finite number `k` of authorizers exactly when it is at least as safe as
serving at the floor `s` (non-strict). -/
theorem veto_beats_all_k_iff (mg nu nuo lamV s ρ : ℝ) (hmg : 0 < mg) (hs1 : s < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∀ k : ℕ, lamV * (mg + nuo) < mg * (s + (1 - s) * ρ ^ k) + nu) ↔ lamV * (mg + nuo) ≤ mg * s + nu := by
  constructor
  · intro h
    by_contra hlt0
    have hlt := not_le.mp hlt0
    have hpos : 0 < mg * (1 - s) := mul_pos hmg (by linarith)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hlt) hpos) hρ1
    rw [lt_div_iff₀ hpos] at hk
    have := h k
    linarith
  · intro h k
    have hp : 0 < mg * (1 - s) * ρ ^ k := mul_pos (mul_pos hmg (by linarith)) (pow_pos hρ0 k)
    linarith

/-- **Control for `no_split` as an equality: endpoint witnesses are needed.** `A = R = id`, the single pair `(1, 1)`,
corner `(0, 0)`: the corner is a lower bound (`no_split` holds), but no design reaches it. -/
theorem no_split_needs_witnesses :
    ¬ ∀ (A R : ℝ → ℝ), Monotone A → Monotone R → ∀ (S : Set (ℝ × ℝ)) (i0 l0 : ℝ), (∀ x ∈ S, i0 ≤ x.1) →
      (∀ x ∈ S, l0 ≤ x.2) → S.Nonempty → ∃ x ∈ S, min (A x.1) (R x.2) ≤ min (A i0) (R l0) := by
  intro H
  obtain ⟨x, hx, hle⟩ := H (fun x => x) (fun x => x) (fun _ _ h => h) (fun _ _ h => h) {((1:ℝ), (1:ℝ))} 0 0
    (fun x hx => by simp only [Set.mem_singleton_iff] at hx; subst hx; norm_num)
    (fun x hx => by simp only [Set.mem_singleton_iff] at hx; subst hx; norm_num)
    (Set.singleton_nonempty _)
  simp only [Set.mem_singleton_iff] at hx
  subst hx
  norm_num at hle

/-- **Proposition 10.10(b), attained.** If, besides the premises of `no_split`, the pure designs are achievable,
`(i0, lC) ∈ S` (all budget on checks) and `(iV, l0) ∈ S` (all budget on the veto), then the better of the two pure
designs reaches `min (A i0) (R l0)` and is at least as safe as every achievable pair. -/
theorem no_split_attained (A R : ℝ → ℝ) (hA : Monotone A) (hR : Monotone R) (S : Set (ℝ × ℝ)) (i0 l0 lC iV : ℝ)
    (hi : ∀ x ∈ S, i0 ≤ x.1) (hl : ∀ x ∈ S, l0 ≤ x.2) (hC : (i0, lC) ∈ S) (hV : (iV, l0) ∈ S) :
    min (min (A i0) (R lC)) (min (A iV) (R l0)) = min (A i0) (R l0) ∧
      ∀ x ∈ S, min (min (A i0) (R lC)) (min (A iV) (R l0)) ≤ min (A x.1) (R x.2) := by
  have hns := no_split A R hA hR S i0 l0 hi hl
  have h1 := hns _ hC
  have h2 := hns _ hV
  have heq : min (min (A i0) (R lC)) (min (A iV) (R l0)) = min (A i0) (R l0) := by
    apply le_antisymm
    · exact le_min ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _))
    · exact le_min h1 h2
  refine ⟨heq, fun x hx => ?_⟩
  rw [heq]
  exact hns x hx

end Veil.InstallControls
